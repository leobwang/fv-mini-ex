/* Guide for H126 (Dateline virtual channels break the ring cycle).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H126_dateline_ring_deadlock_free/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H126` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a staircase of square numbers,
and a dial of m marks read counting down: no ring, no links, no virtual channels, no routes).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32, Vec and v@, spec fn,
proof fn, structs), `Seq::new`, and lemma calls in `proof { }` blocks.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_small_mod, lemma_mod_add_multiples_vanish};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// stairs(a, len): the squares of a, a + 1, …, a + len - 1, as a sequence of length len.
pub open spec fn stairs(a: int, len: int) -> Seq<int> {
    Seq::new(len as nat, |j: int| (a + j) * (a + j))
}

// follows(x, y): on some staircase that starts at a >= 0, y comes right after x. Three numbers
// (a, len, j) witness it. The trigger is the term stairs(a, len)[j].
pub open spec fn follows(x: int, y: int) -> bool {
    exists|a: int, len: int, j: int|
        #![trigger stairs(a, len)[j]]
        0 <= a && 0 <= j && j + 1 < len && stairs(a, len)[j] == x && stairs(a, len)[j + 1] == y
}

// A dial with m marks 0 .. m - 1, read counting down from mark a: entry j is mark a - j, or
// a + m - j once the reading has passed mark 0 (`turned`).
pub struct Mark {
    pub at: u32,
    pub turned: bool,
}

pub open spec fn countdown(m: int, a: int, len: int) -> Seq<Mark> {
    Seq::new(len as nat, |j: int| Mark { at: (if j <= a { a - j } else { a + m - j }) as u32, turned: j > a })
}

// The square of u + 1 is larger than the square of u (for u >= 0). The solver does not multiply
// variables by itself, so this one fact is proved with `nonlinear_arith`.
proof fn sq_grows(u: int)
    requires
        0 <= u,
    ensures
        u * u < (u + 1) * (u + 1),
{
    assert(u * u < (u + 1) * (u + 1)) by (nonlinear_arith)
        requires
            0 <= u,
    ;
}

// ==== Part R ==================================================================================

// R1 · `lemma_small_mod(x, m)` changes the CONTEXT: from 0 <= x < m it gives x % m == x. With a
// variable modulus m the verifier knows only 0 <= x % m < m, not even this. The arguments are
// `nat`, so cast them.
proof fn r1_small_mod(x: int, m: int)
    requires
        0 <= x < m,
    ensures
        x % m == x,
{
    lemma_small_mod(x as nat, m as nat);  // ◀ R1
}

// R2 · `lemma_mod_add_multiples_vanish(b, m)` changes the CONTEXT: for m > 0 it gives
// (m + b) % m == b % m. Adding one m does not change the remainder; the verifier does not know
// that for a variable m.
proof fn r2_vanish(b: int, m: int)
    requires
        0 < m,
    ensures
        (b + m) % m == b % m,
{
    lemma_mod_add_multiples_vanish(b, m);  // ◀ R2
}

// R3 · a goal `exists|a, len, j| P(a, len, j)` (here inside follows) is proved only when a term
// matching its trigger, stairs(a0, len0)[j0], appears in a known fact for some witness with
// P(a0, len0, j0). The verifier never searches for witnesses. An assert that mentions the trigger
// terms at your witness supplies them.
proof fn r3_witness()
    ensures
        follows(9, 16),
{
    // ? assert(follows(9, 16));
    assert(stairs(3, 2)[0] == 9 && stairs(3, 2)[1] == 16);  // ◀ R3
}

// R4 · `let (a, len, j) = choose|a: int, len: int, j: int| P(a, len, j);` changes the CONTEXT:
// when the `exists` is known (here from `requires`), it names one witness, and P holds for it.
// Copy the body of the `exists`, with its trigger. The names are then ordinary values: pass them
// to a lemma. Here the lemma is sq_grows at a + j, the base of x.
proof fn r4_choose(x: int, y: int)
    requires
        follows(x, y),
    ensures
        x < y,
{
    let (a, len, j) = choose|a: int, len: int, j: int|
        #![trigger stairs(a, len)[j]]
        0 <= a && 0 <= j && j + 1 < len && stairs(a, len)[j] == x && stairs(a, len)[j + 1] == y;
    // ? assert(x < y);
    sq_grows(a + j);  // ◀ R4
}

// R5 · a fact about a whole chain p, of any length, needs INDUCTION: a proof fn that calls itself
// on the shorter chain p.drop_first() (p without its first entry), with `decreases p.len()`. The
// call adds its `ensures` for the tail to the CONTEXT. Its `requires` are goals at the call: the
// tail must still have length >= 2, hence the `if`. The link facts of the tail are p's own,
// shifted by one, and the verifier sees that by itself.
proof fn r5_induct(p: Seq<int>)
    requires
        p.len() >= 2,
        forall|j: int| 0 <= j < p.len() - 1 ==> #[trigger] p[j] < p[j + 1],
    ensures
        p[0] < p.last(),
    decreases p.len(),
{
    // ? r5_induct(p.drop_first());
    if p.len() > 2 {
        r5_induct(p.drop_first());  // ◀ R5
    }
}

// R6 · a goal `exists|p: Seq<int>| …` whose trigger is `p.last()` is proved by a literal witness:
// `let p = seq![…];`, the facts its body needs (here two follows, each by R3), and then an assert
// that mentions p.last(). The length and every entry of a seq! literal are known.
proof fn r6_seq_witness()
    ensures
        exists|p: Seq<int>|
            #![trigger p.last()]
            p.len() >= 3 && p.last() == 25 && forall|j: int| 0 <= j < p.len() - 1 ==> follows(#[trigger] p[j], p[j + 1]),
{
    let p = seq![9int, 16, 25];
    assert(stairs(3, 2)[0] == 9 && stairs(3, 2)[1] == 16);
    assert(stairs(4, 2)[0] == 16 && stairs(4, 2)[1] == 25);  // ◀ R6
    assert(p.last() == 25);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: two laps off. For 2m <= x < 3m, x % m == x - 2m: take one m off twice (R2 at
// x - m, then at x - 2m), and finish with R1 at x - 2m.
proof fn w1_two_laps(x: int, m: int)
    requires
        0 < m,
        2 * m <= x < 3 * m,
    ensures
        x % m == x - 2 * m,
{
    lemma_mod_add_multiples_vanish(x - m, m);  // ◀ W1
    lemma_mod_add_multiples_vanish(x - 2 * m, m);  // ◀ W1
    lemma_small_mod((x - 2 * m) as nat, m as nat);  // ◀ W1
}

// W2 · a loop that builds countdown(m, a, len): the current mark `cur` and the flag `turned` each
// have an invariant tying them to j, and "every entry pushed so far is right" ties v to the spec.
// The ensures `v@ == countdown(…)` then follows entry by entry, with no `=~=` step.
fn w2_countdown(m: u32, a: u32, len: u32) -> (v: Vec<Mark>)
    requires
        a < m,
        len <= m,
    ensures
        v@ == countdown(m as int, a as int, len as int),
{
    let mut v: Vec<Mark> = Vec::new();
    let mut cur: u32 = a;
    let mut turned = false;
    for j in 0..len
        invariant
            a < m,
            len <= m,
            v.len() == j,
            cur == if j <= a { a - j } else { a + m - j },  // ◀ W2
            turned == (j > a),
            forall|i: int| 0 <= i < j ==> v[i] == countdown(m as int, a as int, len as int)[i],  // ◀ W2
    {
        v.push(Mark { at: cur, turned: turned });
        if cur == 0 {
            cur = m - 1;
            turned = true;
        } else {
            cur = cur - 1;
        }
    }
    v
}

// W3 · R4 + R5: along a chain of follows, the first number is smaller than the last (R4 for the
// first link, R5 for the rest), so a chain never comes back to where it started.
proof fn w3_grows(p: Seq<int>)
    requires
        p.len() >= 2,
        forall|j: int| 0 <= j < p.len() - 1 ==> follows(#[trigger] p[j], p[j + 1]),
    ensures
        p[0] < p.last(),
    decreases p.len(),
{
    r4_choose(p[0], p[1]);  // ◀ W3
    if p.len() > 2 {
        w3_grows(p.drop_first());  // ◀ W3
    }
}

proof fn w3_no_return(p: Seq<int>)
    requires
        p.len() >= 2,
        forall|j: int| 0 <= j < p.len() - 1 ==> follows(#[trigger] p[j], p[j + 1]),
    ensures
        p[0] != p.last(),
{
    w3_grows(p);  // ◀ W3
}

} // verus!
