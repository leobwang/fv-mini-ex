/* Guide for M203 (Group-wise absmax int8 quantization).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M203_groupwise_int8_quant/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M203` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy problem.rs outside the problem folder (for example to
    /tmp/m203.rs), edit the copy and run `tools/check-file /tmp/m203.rs`: it verifies any .rs file
    with the learner settings.
  - `./check -v verus M203` checks problem.rs and prints its whole output. Plain `./check` keeps
    the last 25 lines and only the message and location of each earlier error, and hides the
    trigger notes that Verus prints for the foralls.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (noise readings in the rooms of
a building, 8 rooms per floor; the loudest room of a floor stands in for a maximum over a stretch
of a Vec, and a floor's fan count stands in for a value computed once per stretch).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u32/i32,
Vec and v@, push, spec fn, proof fn, proof blocks, if/else), and calling a fn whose `requires`
must hold at the call.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A building's noise readings, one u32 per room, floor after floor, 8 rooms per floor: floor f is
// entries 8 * f .. 8 * f + 8. loudest(v, lo, n) is the largest reading among the n rooms that
// start at entry lo (0 for no rooms). Like most recursive spec fns on a stretch of a sequence, it
// peels off the LAST room: loudest(v, lo, n) is defined from loudest(v, lo, n - 1).
spec fn loudest(v: Seq<u32>, lo: int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        let rest = loudest(v, lo, (n - 1) as nat);
        if v[lo + n - 1] > rest { v[lo + n - 1] as int } else { rest }
    }
}

// ==== Part R ==================================================================================

// R1 · the invariant `m == loudest(v@, lo, j)` of a running-maximum loop changes the GOAL LIST: it
// must be kept by one pass, where m may grow to the reading at lo + j. The recursive spec fn
// unfolds one level wherever it is mentioned, so loudest(v@, lo, j + 1) is known to be the larger
// of loudest(v@, lo, j) and that reading: no assert is needed. Two levels down is not known.
// A bound on m (m <= 1000) is a separate invariant: the equation alone does not give it, because
// a bound on loudest is a fact about all levels (R2's kind of fact).
fn r1_loudest(v: &Vec<u32>, lo: usize) -> (m: u32)
    requires
        lo + 8 <= v.len(),
        forall|i: int| 0 <= i < v.len() ==> v[i] <= 1000,
    ensures
        m <= 1000,
        m == loudest(v@, lo as int, 8),
{
    let mut m: u32 = 0;
    for j in 0..8
        invariant
            lo + 8 <= v.len(),
            forall|i: int| 0 <= i < v.len() ==> v[i] <= 1000,
            m <= 1000,  // ◀ R1
            m == loudest(v@, lo as int, j as nat),  // ◀ R1
    {
        let a = v[lo + j];
        if a > m {
            m = a;
        }
    }
    // ? assert(m >= v[lo + 7]);
    // ? assert(m >= v[lo + 6]);
    m
}

// R2 · a recursive proof fn (induction on n) changes the CONTEXT of its callers: "every room in
// the stretch is at most loudest(v, lo, n)" is a fact about all n levels, so no fixed number of
// unfoldings gives it. The proof: unfold once (automatic); if room i is the last one, the unfolding
// says it; otherwise the recursive call on n - 1 gives it for the shorter stretch. `decreases n`
// makes the call legal, and the guard keeps its `requires` true.
proof fn r2_at_most_loudest(v: Seq<u32>, lo: int, n: nat, i: int)
    requires
        lo <= i < lo + n,
    ensures
        v[i] <= loudest(v, lo, n),
    decreases n,
{
    // ? r2_at_most_loudest(v, lo, (n - 1) as nat, i);
    if i < lo + n - 1 {
        r2_at_most_loudest(v, lo, (n - 1) as nat, i);  // ◀ R2
    }
}

// R3 · `/` by a LITERAL changes the CONTEXT with no call: x == 10 * (x / 10) + x % 10 and
// 0 <= x % 10 < 10 are known, so every linear consequence is too. Two of them matter: a rounded-up
// quotient covers its dividend (p <= 10 * ((p + 9) / 10)), and an index in the stretch of length 8
// that starts at 8 * f lies on floor f (i / 8 == f). By a VARIABLE divisor w neither is known.
proof fn r3_literal_division(p: int, i: int, f: int, w: int)
    requires
        0 <= p,
        8 * f <= i < 8 * f + 8,
        1 <= w,
{
    // ? assert(p <= 10 * ((p + 9) / 10));
    // ? assert(i / 8 == f);
    // ? assert(p <= w * ((p + w - 1) / w));
}

// R4 · a nested loop: the INNER loop is isolated like any loop. Inside it, what the outer body
// learned before it (c < 100 from `let c = …`) is NOT known: restate it in the inner invariant.
// After the inner loop, facts about variables it does not modify are known again.
fn r4_fans(nf: usize) -> (t: Vec<u32>)
    requires
        nf <= 1000,
    ensures
        t.len() == 8 * nf,
{
    let mut t: Vec<u32> = Vec::new();
    for f in 0..nf
        invariant
            nf <= 1000,
            t.len() == 8 * f,
    {
        let c: u32 = (f % 100) as u32;
        for k in 0..8
            invariant
                c < 100,  // ◀ R4
                t.len() == 8 * f + k,
        {
            // ? assert(f % 100 == c);
            t.push(c + 1);
        }
        // ? assert(c == f % 100);
    }
    t
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a floor gets fans = (loudest + 9) / 10, rounded up so that 10 * fans covers its
// loudest room, and one room's spare capacity 10 * fans - level is computed by the given
// w1_spare, whose `requires` is a goal at the call. r1_loudest gives the floor's maximum m (and
// m <= 1000, so m + 9 cannot overflow); the R2 lemma, called on THAT room, puts the room below m;
// R3 says 10 * fans >= m with no call.
fn w1_spare(level: u32, fans: u32) -> (r: u32)
    requires
        fans <= 200,
        level <= 10 * fans,
    ensures
        r == 10 * fans - level,
{
    10 * fans - level
}

fn w1_room_spare(v: &Vec<u32>, f: usize, k: usize) -> (r: u32)
    requires
        8 * f + 8 <= v.len(),
        k < 8,
        forall|i: int| 0 <= i < v.len() ==> v[i] <= 1000,
    ensures
        r + v[8 * f + k] == 10 * ((loudest(v@, 8 * f as int, 8) + 9) / 10),
{
    let m = r1_loudest(v, 8 * f);
    proof {
        r2_at_most_loudest(v@, 8 * f as int, 8, 8 * f + k);  // ◀ W1
    }
    let fans: u32 = (m + 9) / 10;
    w1_spare(v[8 * f + k], fans)
}

// W2 · R4 + W1 + push loops: one entry of `fans` per floor and one entry of `spare` per room. The
// outer body computes the floor's fan count c and pushes it BEFORE the inner loop, so fans[f]
// exists while the floor's rooms are done. The inner loop restates what it needs about the outer
// body's locals m and c (R4), and where c sits in `fans`, which links c to fans[i / 8] (R3).
fn w2_all_rooms(v: &Vec<u32>, nf: usize) -> (r: (Vec<u32>, Vec<u32>))
    requires
        v.len() == 8 * nf,
        forall|i: int| 0 <= i < v.len() ==> v[i] <= 1000,
    ensures
        r.0.len() == nf,
        r.1.len() == v.len(),
        forall|i: int| 0 <= i < v.len() ==> r.1[i] + v[i] == 10 * r.0[i / 8],
{
    let mut fans: Vec<u32> = Vec::new();
    let mut spare: Vec<u32> = Vec::new();
    for f in 0..nf
        invariant
            v.len() == 8 * nf,
            forall|i: int| 0 <= i < v.len() ==> v[i] <= 1000,
            fans.len() == f,
            spare.len() == 8 * f,
            forall|i: int| 0 <= i < 8 * f ==> spare[i] + v[i] == 10 * fans[i / 8],
    {
        let m = r1_loudest(v, 8 * f);
        let c: u32 = (m + 9) / 10;
        fans.push(c);
        for k in 0..8
            invariant
                v.len() == 8 * nf,
                f < nf,
                m <= 1000,
                c == (m + 9) / 10,  // ◀ W2
                m == loudest(v@, 8 * f as int, 8),
                fans[f as int] == c,  // ◀ W2
                spare.len() == 8 * f + k,
                forall|i: int| 0 <= i < 8 * f + k ==> spare[i] + v[i] == 10 * fans[i / 8],
        {
            proof {
                r2_at_most_loudest(v@, 8 * f as int, 8, 8 * f + k);
            }
            let r = w1_spare(v[8 * f + k], c);
            spare.push(r);
        }
    }
    (fans, spare)
}

} // verus!
