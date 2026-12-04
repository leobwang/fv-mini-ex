/* Guide for H105 (DER SEQUENCE children stay inside their parent).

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
  - From a terminal: `tools/check-file verus/hard/15_security_sandboxing_crypto_arithmetic/H105_der_sequence_children/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H105` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
  - `./check -v verus H105` checks problem.rs and prints its whole output. Plain `./check` keeps
    only the last 25 lines, and on a failing run those are often trigger notes, with the
    `error:` line and its ✔/✘ tree cut off above them.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (items with a one-byte length
and no tag, not DER children).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u8/usize, Vec and v@,
slices and s@, Seq and subrange, tuples, spec fn, proof fn) and M185 (room tests by subtraction,
naming one entry to refute a Seq equality, assert forall … implies … by).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// lc(n): a toy length code for n < 256: one byte [n] when n < 0xF0, else the marker 0xF0 and then
// n, [0xF0, n]. One value, one spelling: [0xF0, 5] is not lc(5).
pub open spec fn lc(n: nat) -> Seq<u8> {
    if n < 0xF0 {
        seq![n as u8]
    } else {
        seq![0xF0u8, n as u8]
    }
}

// lc_at(s, p, n): the bytes of s from position p on start with lc(n).
pub open spec fn lc_at(s: Seq<u8>, p: int, n: nat) -> bool {
    p + lc(n).len() <= s.len() && s.subrange(p, p + lc(n).len()) == lc(n)
}

// item_at(s, p, e, it): an item at p that ends inside the window [p, e). The byte s[p] is the
// item's length, and its body is s[it.0 .. it.1), right after that byte.
pub open spec fn item_at(s: Seq<u8>, p: int, e: int, it: (usize, usize)) -> bool {
    &&& p < e
    &&& it.0 == p + 1
    &&& it.1 == p + 1 + s[p]
    &&& it.1 <= e
}

// items(s, p, e, its): the window [p, e) is exactly the items its, back to back. Like most
// recursive spec fns on sequences of records it peels off the FIRST element.
pub open spec fn items(s: Seq<u8>, p: int, e: int, its: Seq<(usize, usize)>) -> bool
    decreases its.len(),
{
    if its.len() == 0 {
        p == e
    } else {
        item_at(s, p, e, its[0]) && items(s, its[0].1 as int, e, its.drop_first())
    }
}

// ==== Part R ==================================================================================

// R1 · a window end e <= s.len() changes the GOAL: "inside the window" means every bound is
// tested against e. The length byte is attacker data, so the test `n <= e - p - 1` (a
// subtraction, safe once p < e is known) is what keeps the item inside [p, e). Testing against
// s.len() instead lets an item run past e into whatever follows it in s.
fn r1_window(s: &[u8], p: usize, e: usize) -> (r: Option<(usize, usize)>)
    requires
        p <= e <= s.len(),
    ensures
        r matches Some(it) ==> item_at(s@, p as int, e as int, it),
        r is None ==> forall|it: (usize, usize)| !item_at(s@, p as int, e as int, it),
{
    if p == e {
        return None;
    }
    let n = s[p] as usize;
    // ? assert(p + 1 + n <= e);
    if n > e - p - 1 { return None; }  // ◀ R1
    Some((p + 1, p + 1 + n))
}

// R2 · `assert(s@.subrange(a, b) =~= t);` changes the CONTEXT where the equality sits inside a
// spec fn. An == between sequences written directly in an ensures is compared entry by entry
// for you (M185's R3); an == inside a spec fn's body (here lc_at) is not. The =~= at the return
// does the comparison, and the spec fn's == then follows.
fn r2_ext(s: &[u8], p: usize) -> (r: Option<usize>)
    ensures
        r matches Some(n) ==> n < 256 && lc_at(s@, p as int, n as nat),
{
    if p < s.len() && s[p] < 0xF0 {
        let n = s[p] as usize;
        // ? assert(lc_at(s@, p as int, n as nat));
        assert(s@.subrange(p as int, p + 1) =~= lc(n as nat));  // ◀ R2
        return Some(n);
    }
    None
}

// R3 · naming one entry of an encoding changes the CONTEXT: it makes the verifier compare two
// encodings that both start at p. A prefix-free code (no codeword is a proper prefix of another)
// has at most one value at p, but the verifier looks inside the two subrange equalities only at
// entries some line names. Naming lc(n)[0] as s[p] is enough: it then splits lc's two cases for
// both values and compares the second byte itself.
proof fn r3_unique(s: Seq<u8>, p: int, n: nat, m: nat)
    requires
        0 <= p,
        n < 256,
        m < 256,
        lc_at(s, p, n),
        lc_at(s, p, m),
    ensures
        n == m,
{
    assert(lc(n)[0] == s[p]);  // ◀ R3
}

// R4 · `=~=` on cons and concat changes the CONTEXT. Unfolding items one step on seq![it] + rest
// needs "(seq![it] + rest).drop_first() is rest"; moving one item from the tail to the prefix
// needs "xs + (seq![it] + rest) is xs.push(it) + rest". Both are true but not known where the
// sequences are arguments of a spec fn (items(…, xs + …)): =~= makes the verifier compare the
// two sides entry by entry, and then items of one is items of the other.
proof fn r4_cons(s: Seq<u8>, a: int, e: int, xs: Seq<(usize, usize)>, it: (usize, usize), rest: Seq<(usize, usize)>)
    requires
        item_at(s, it.0 - 1, e, it),
        items(s, it.1 as int, e, rest),
    ensures
        items(s, it.0 - 1, e, seq![it] + rest),
        items(s, a, e, xs + (seq![it] + rest)) ==> items(s, a, e, xs.push(it) + rest),
{
    assert((seq![it] + rest).drop_first() =~= rest);  // ◀ R4
    assert(xs + (seq![it] + rest) =~= xs.push(it) + rest);  // ◀ R4
}

// R5 · a lemma call inside `assert forall … implies … by { … }` changes the CONTEXT for one
// arbitrary value: the call's ensures holds for that value, and the assert forall turns it into a
// forall. This is how a uniqueness lemma about two values (R3) says "every m at p is n".
proof fn r5_call(s: Seq<u8>, p: int, n: nat)
    requires
        0 <= p,
        n < 256,
        lc_at(s, p, n),
    ensures
        forall|m: nat| m < 256 && #[trigger] lc_at(s, p, m) ==> m == n,
{
    assert forall|m: nat| m < 256 && #[trigger] lc_at(s, p, m) implies m == n by {
        r3_unique(s, p, n, m);  // ◀ R5
    }
}

// R6 · `#![trigger t]` on a forall changes the CONTEXT: the forall is used only for values whose
// term t appears in the proof. Verus picks the trigger by itself when there is none, and for
// "a decomposition of [p, e) extends xs" it picks the LEFT side, items(s, p, e, rest). Where the
// forall is used (after a loop, in its step) the terms at hand are on the RIGHT side,
// items(s, a, e, xs + rest), so the automatic trigger never fires.
proof fn r6_trigger(s: Seq<u8>, a: int, p: int, e: int, xs: Seq<(usize, usize)>)
    requires
        p == e,
        forall|rest: Seq<(usize, usize)>|
            #![trigger items(s, a, e, xs + rest)]  // ◀ R6
            items(s, p, e, rest) ==> items(s, a, e, xs + rest),
    ensures
        items(s, a, e, xs),
{
    assert(xs + Seq::<(usize, usize)>::empty() =~= xs);
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R6: split the window [a, e) into its items, or None when no split exists.
//   Two invariants beside a <= p <= e <= s.len():
//     back  every split rest of [p, e) extends done to a split of [a, e) (for Some),
//           triggered on its right side (R6);
//     fwd   every split of [a, e) has done.len() items before p, and the tail after them
//           splits [p, e) (for None).
//   Before the loop fwd holds with the whole split as the tail; the body re-proves back by R4
//   and fwd by one drop_first =~=. Items here are fixed by the length byte, so no uniqueness
//   lemma is needed; the exercise's children need one in the fwd step (R5).
fn w1_walk(s: &[u8], a: usize, e: usize) -> (r: Option<Vec<(usize, usize)>>)
    requires
        a <= e <= s.len(),
    ensures
        r matches Some(its) ==> items(s@, a as int, e as int, its@),
        r is None ==> forall|its: Seq<(usize, usize)>| !items(s@, a as int, e as int, its),
{
    let mut done: Vec<(usize, usize)> = Vec::new();
    let mut p = a;
    assert forall|its: Seq<(usize, usize)>| items(s@, a as int, e as int, its)
        implies items(s@, a as int, e as int, its.subrange(0, its.len() as int)) by {
        assert(its.subrange(0, its.len() as int) =~= its);  // ◀ W1
    }
    while p < e
        invariant
            a <= p <= e <= s.len(),
            forall|rest: Seq<(usize, usize)>|
                #![trigger items(s@, a as int, e as int, done@ + rest)]
                items(s@, p as int, e as int, rest) ==> items(s@, a as int, e as int, done@ + rest),
            forall|its: Seq<(usize, usize)>| #[trigger] items(s@, a as int, e as int, its)
                ==> done@.len() <= its.len()
                && items(s@, p as int, e as int, its.subrange(done@.len() as int, its.len() as int)),
        decreases e - p,
    {
        match r1_window(s, p, e) {
            None => {
                // ? assert(forall|its: Seq<(usize, usize)>| !items(s@, a as int, e as int, its));
                return None;
            },
            Some(it) => {
                assert forall|rest: Seq<(usize, usize)>| items(s@, it.1 as int, e as int, rest)
                    implies #[trigger] items(s@, a as int, e as int, done@.push(it) + rest) by {
                    r4_cons(s@, a as int, e as int, done@, it, rest);  // ◀ W1
                }
                assert forall|its: Seq<(usize, usize)>| #[trigger] items(s@, a as int, e as int, its)
                    implies done@.len() + 1 <= its.len()
                    && items(s@, it.1 as int, e as int, its.subrange(done@.len() + 1 as int, its.len() as int)) by {
                    let tail = its.subrange(done@.len() as int, its.len() as int);
                    assert(tail.drop_first() =~= its.subrange(done@.len() + 1 as int, its.len() as int));  // ◀ W1
                }
                done.push(it);
                p = it.1;
            },
        }
    }
    assert(done@ + Seq::<(usize, usize)>::empty() =~= done@);  // ◀ W1
    Some(done)
}

} // verus!
