/* Guide for M164 (Directory doubling in extendible hashing).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M164_extendible_hash_directory_doubling/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M164` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a radix node that picks a
child by the TOP bits of a 16-bit key, no hash directory, no low-bit mask).
Assumed: Verus basics (fn, proof fn, requires/ensures, for loops with invariants, u16/u32, Vec
and v@, Vec::push, spec fn, forall), and `assert(F) by (bit_vector);` for facts about bits (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A radix-tree node with fan-out 2^k picks a child by the top k bits of a 16-bit key x:
// top(x, k) = x >> (16 - k). In spec code `16 - k` is an int, so it is cast back to u16 for >>.
spec fn top(x: u16, k: u16) -> u16 {
    x >> ((16 - k) as u16)
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires A;` with a variable shift amount changes the GOAL:
// F goes to the bit-vector solver, which knows what >>, << and & do for every shift amount k,
// but sees only F and A, not the function's requires. Here F holds only for small k (for k = 16,
// 1u16 << k is 0), so the bound on k is passed in A. A spec fn call in F (top here) is unfolded
// for it. The ordinary solver, without by (bit_vector), knows nothing about >>.
proof fn r1_top_bound(x: u16, k: u16)
    requires
        k <= 8,
    ensures
        top(x, k) < (1u16 << k),
{
    // ? assert(top(x, k) < (1u16 << k));
    // ? assert(top(x, k) < (1u16 << k)) by (bit_vector);
    assert(top(x, k) < (1u16 << k)) by (bit_vector) requires k <= 8;  // ◀ R1
}

// R2 · a name bound by `let` changes nothing for the bit-vector solver: inside `by (bit_vector)`,
// `a` is just some u16. Its definition reaches the solver only as a line of A
// (`a == top(…)`), or by writing the call `top(…)` in F itself.
proof fn r2_let(x: u16, k: u16)
    requires
        k < 8,
    ensures
        top(x, (k + 1) as u16) / 2 == top(x, k),
{
    let a = top(x, (k + 1) as u16);
    let b = top(x, k);
    assert(a / 2 == b) by (bit_vector)
        requires
            a == top(x, (k + 1) as u16),  // ◀ R2
            b == top(x, k),  // ◀ R2
            k < 8;
}

// R3 · `assert forall|x: u16| P(x) by { … }` changes the CONTEXT: a fact about every key, proved
// for one arbitrary x inside the block. The block holds the bit_vector assert about that x. The
// ordinary solver then uses it at the length of c, which the bit-vector solver cannot see (c is
// a Vec, not a machine integer).
fn r3_all_keys(c: &Vec<u32>)
    requires
        c.len() == 256,
    ensures
        forall|x: u16| top(x, 8) < c.len(),
{
    assert forall|x: u16| top(x, 8) < c.len() by {
        // ? assert(top(x, 8) < 256);
        assert(top(x, 8) < 256) by (bit_vector);  // ◀ R3
    }
}

// R4 · `let mut w = a.clone();` then pushes, with the invariant `w@ == a@ + b@.subrange(0, j)`,
// change the GOAL LIST: "w is a, then the first j entries of b". After clone, w@ == a@ is known
// with no step (for a Vec of integers). `+` on sequences is concatenation, and an `==` between
// sequences in an invariant is proved element by element, so each push keeps it.
fn r4_append(a: &Vec<u64>, b: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        w@ == a@ + b@,
{
    let mut w = a.clone();
    // ? assert(w@ == a@);
    for j in 0..b.len()
        invariant
            w@ == a@ + b@.subrange(0, j as int),  // ◀ R4
    {
        w.push(b[j]);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a node grows its fan-out from 2^k to 2^(k+1). The new child table c2 gives
// child j the entry c[j / 2] of the old table c. Then every key reaches the same entry as before.
//   inside an assert forall over every key x (R3): two bit_vector facts about x, with the bound
//   on k in the requires (R1) and the calls written out (R2): the new index is in range of c2,
//   and halved it is the old index. The ordinary solver then fires the requires' forall at j.
proof fn w1_fanout_doubling(c: Seq<u32>, c2: Seq<u32>, k: u16)
    requires
        k < 8,
        c.len() == 1u16 << k,
        c2.len() == 1u16 << ((k + 1) as u16),
        forall|j: int| 0 <= j < c2.len() ==> #[trigger] c2[j] == c[j / 2],
    ensures
        forall|x: u16| c2[top(x, (k + 1) as u16) as int] == c[top(x, k) as int],
{
    assert forall|x: u16| c2[top(x, (k + 1) as u16) as int] == c[top(x, k) as int] by {
        assert(top(x, (k + 1) as u16) < (1u16 << ((k + 1) as u16))) by (bit_vector) requires k < 8;  // ◀ W1
        assert(top(x, (k + 1) as u16) / 2 == top(x, k)) by (bit_vector) requires k < 8;  // ◀ W1
    }
}

} // verus!
