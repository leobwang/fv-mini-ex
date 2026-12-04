/* Guide for H093 (NAT rewrite with incremental checksum).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H093_nat_incremental_checksum/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H093` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (byte sequences, a plain total
and residues mod 7: no words, no one's-complement addition, no checksum).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, Seq with s.len(), s[i],
s.drop_last(), s.update(k, v), recursive spec fns with decreases, lemma calls, `%` by a literal).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tot(s) = s[0] + ... + s[n-1], peeling off the LAST byte.
pub open spec fn tot(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { tot(s.drop_last()) + s.last() }
}

// Writing x at byte i changes the total by x - t[i]. Proved by induction on t.
proof fn tot_update(t: Seq<u8>, i: int, x: u8)
    requires
        0 <= i < t.len(),
    ensures
        tot(t.update(i, x)) == tot(t) - t[i] + x,
    decreases t.len(),
{
    if i < t.len() - 1 {
        assert(t.update(i, x).drop_last() =~= t.drop_last().update(i, x));
        tot_update(t.drop_last(), i, x);
    } else {
        assert(t.update(i, x).drop_last() =~= t.drop_last());
    }
}

// tot(s) is 0 exactly when every byte is 0. Proved by induction.
proof fn tot_zero(t: Seq<u8>)
    ensures
        tot(t) >= 0,
        tot(t) == 0 <==> (forall|i: int| 0 <= i < t.len() ==> t[i] == 0),
    decreases t.len(),
{
    if t.len() > 0 {
        tot_zero(t.drop_last());
        if tot(t) == 0 {
            assert forall|i: int| 0 <= i < t.len() implies t[i] == 0 by {
                if i < t.len() - 1 {
                    assert(t.drop_last()[i] == t[i]);
                }
            }
        }
    }
}

// ==== Part R ==================================================================================

// R1 · a `Ghost(s): Ghost<Seq<u8>>` parameter is data the spec can talk about but the code cannot
// read. The `requires` that ties an exec argument to it (`s[k] == x`) changes the CONTEXT: it is
// the only bridge between what the code computes and what the `ensures` says about s. A caller
// passes `Ghost(e)` and must prove the `requires` with s := e.
fn r1_bump(x: u8, Ghost(s): Ghost<Seq<u8>>, Ghost(k): Ghost<int>) -> (r: u8)
    requires
        0 <= k < s.len(),
        s[k] == x,  // ◀ R1
        x < 255,
    ensures
        r == s[k] + 1,
{
    // ? let n = s.len();
    x + 1
}

// R2 · `let j = choose|j: int| P(j);` changes the CONTEXT: when `exists|j: int| P(j)` is known (here
// from the `requires`), P(j) is known for this j, and nothing else about it. Then j can be used
// like any other index: here, to point at a byte that a later `update` at another index keeps.
proof fn r2_choose(s: Seq<u8>, c: int, v: u8)
    requires
        0 <= c < s.len(),
        exists|j: int| 0 <= j < s.len() && j != c && s[j] != 0,
    ensures
        tot(s.update(c, v)) > 0,
{
    let j = choose|j: int| 0 <= j < s.len() && j != c && s[j] != 0;
    // ? assert(s[j] != 0 && j != c);
    tot_zero(s.update(c, v));
    assert(s.update(c, v)[j] != 0);  // ◀ R2
}

// R3 · an `exists` GOAL (here, in the `requires` of a callee) is proved only when a term for a
// witness is in the context: the verifier does not search for one. `assert(P(w));` supplies the
// term at w, so the `exists` follows. The witness must be stated on the sequence the callee sees
// (`t.update(i, 9)`, not s).
fn r3_callee(Ghost(t): Ghost<Seq<u8>>)
    requires
        exists|j: int| 0 <= j < t.len() && t[j] != 0,
{
}

fn r3_witness(Ghost(s): Ghost<Seq<u8>>, Ghost(w): Ghost<int>, Ghost(i): Ghost<int>)
    requires
        0 <= w < s.len(),
        0 <= i < s.len(),
        w != i,
        s[w] != 0,
{
    // ? assert(s[w] != 0);
    assert(s.update(i, 9)[w] != 0);  // ◀ R3
    r3_callee(Ghost(s.update(i, 9)));
}

// R4 · exec `!a` (bitwise not) has no arithmetic meaning outside `by (bit_vector)`. The assert
// `assert(!a == 0xFFu8 - a) by (bit_vector);` adds that meaning to the CONTEXT. It holds only at
// the width of a's type: the same text with a u32 operand is false.
fn r4_not(a: u8) -> (r: u8)
    ensures
        r == 255 - a,
{
    // ? assert(!a == 0xFFu8 - a);
    // ? assert(!(a as u32) == 0xFFu32 - (a as u32)) by (bit_vector);
    assert(!a == 0xFFu8 - a) by (bit_vector);  // ◀ R4
    !a
}

// R5 · after writing two bytes, the total's change is the sum of the two lemma facts, one per
// `update` (each call changes the CONTEXT for the sequence it names). Residues by a literal
// modulus then combine by themselves: from tot(s) % 7 == 0 and r % 7 == (s[c] + s[k] - v) % 7 the
// verifier gets the new total's residue with no lemma about %.
proof fn r5_residue(s: Seq<u8>, c: int, k: int, v: u8, r: u8)
    requires
        0 <= c < s.len(),
        0 <= k < s.len(),
        c != k,
        tot(s) % 7 == 0,
        r % 7 == (s[c] + s[k] - v) % 7,
    ensures
        tot(s.update(k, v).update(c, r)) % 7 == 0,
{
    // ? assert(tot(s.update(k, v)) == tot(s) - s[k] + v);
    tot_update(s, k, v);  // ◀ R5
    tot_update(s.update(k, v), c, r);  // ◀ R5
}

// R6 · updates at different indices commute, and a later update at the same index wins, but as
// arguments of a spec fn the two spellings are different terms.
// `assert(s.update(i, a).update(c, x).update(j, b).update(c, y) =~= s.update(i, a).update(j, b).update(c, y));`
// compares them element by element (CONTEXT: they are equal), so a fact about one is a fact about
// the other.
proof fn r6_commute(s: Seq<u8>, i: int, j: int, c: int, a: u8, b: u8, x: u8, y: u8)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
        0 <= c < s.len(),
        tot(s.update(i, a).update(c, x).update(j, b).update(c, y)) == 100,
    ensures
        tot(s.update(i, a).update(j, b).update(c, y)) == 100,
{
    assert(s.update(i, a).update(c, x).update(j, b).update(c, y) =~= s.update(i, a).update(j, b).update(c, y));  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R5: write v at byte k and a fix-up byte r at byte c, keep the total 0 mod 7 and keep a
// nonzero byte other than c. The witness j comes from the `requires` (R2); the residue from two
// lemma calls (R5).
proof fn w1_fixup(s: Seq<u8>, c: int, k: int, v: u8, r: u8)
    requires
        0 <= c < s.len(),
        0 <= k < s.len(),
        c != k,
        tot(s) % 7 == 0,
        exists|j: int| 0 <= j < s.len() && j != c && s.update(k, v)[j] != 0,
        r % 7 == (s[c] + s[k] - v) % 7,
    ensures
        tot(s.update(k, v).update(c, r)) % 7 == 0,
        tot(s.update(k, v).update(c, r)) > 0,
{
    tot_update(s, k, v);  // ◀ W1
    tot_update(s.update(k, v), c, r);  // ◀ W1
    let j = choose|j: int| 0 <= j < s.len() && j != c && s.update(k, v)[j] != 0;
    tot_zero(s.update(k, v).update(c, r));  // ◀ W1
    assert(s.update(k, v).update(c, r)[j] != 0);  // ◀ W1
}

// W2 · R1 + R3 + R6: an exec fn on ghost data, called twice in a row. The first call's `ensures`
// about the intermediate sequence (named with `let ghost`) is the second call's `requires`; a
// witness assert gives the second call its `exists` (R3), and one `=~=` turns the doubly updated
// sequence into the one the `ensures` names (R6).
fn w2_step(x: u8, m: u8, v: u8, Ghost(s): Ghost<Seq<u8>>, Ghost(c): Ghost<int>, Ghost(k): Ghost<int>) -> (r: u8)
    requires
        0 <= c < s.len(),
        0 <= k < s.len(),
        c != k,
        s[c] == x,
        s[k] == m,
        tot(s) % 7 == 0,
        exists|j: int| 0 <= j < s.len() && j != c && s.update(k, v)[j] != 0,
    ensures
        tot(s.update(k, v).update(c, r)) % 7 == 0,
        tot(s.update(k, v).update(c, r)) > 0,
{
    let r = ((x as u32 + m as u32 + 259 - v as u32) % 7) as u8;
    proof {
        w1_fixup(s, c, k, v, r);  // ◀ W2
    }
    r
}

fn w2_two_steps(x: u8, m1: u8, m2: u8, v1: u8, v2: u8, Ghost(s): Ghost<Seq<u8>>, Ghost(w): Ghost<int>) -> (r: u8)
    requires
        s.len() == 4,
        s[3] == x,
        s[0] == m1,
        s[1] == m2,
        tot(s) % 7 == 0,
        0 <= w < 3,
        w != 0,
        w != 1,
        s[w] != 0,
    ensures
        tot(s.update(0, v1).update(1, v2).update(3, r)) % 7 == 0,
{
    assert(s.update(0, v1)[w] != 0);  // ◀ W2
    let r1 = w2_step(x, m1, v1, Ghost(s), Ghost(3), Ghost(0));
    let ghost s1 = s.update(0, v1).update(3, r1);
    assert(s1.update(1, v2)[w] != 0);  // ◀ W2
    let r2 = w2_step(r1, m2, v2, Ghost(s1), Ghost(3), Ghost(1));
    assert(s1.update(1, v2).update(3, r2) =~= s.update(0, v1).update(1, v2).update(3, r2));  // ◀ W2
    r2
}

} // verus!
