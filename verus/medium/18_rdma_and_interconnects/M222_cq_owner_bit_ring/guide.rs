/* Guide for M222 (Poll a CQ by its owner bit).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M222_cq_owner_bit_ring/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M222` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sushi belt of 16 plates with
a 32-bit turn counter; no completion ring, no owner bit).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, &mut self with old/final,
spec fn, proof fn, proof blocks).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A sushi belt carries 16 plates. Its turn counter t is a u32 that wraps; t_g is the unbounded
// number of turns, a ghost nat, so t == t_g % 2^32. After g turns the plate in front is g % 16,
// and (g / 16) % 2 is the parity of the lap.
struct Belt {
    t: u32,
    t_g: Ghost<nat>,
}

// ==== Part R ==================================================================================

// R1 · `assert(t & 15 == t % 16) by (bit_vector);` changes the CONTEXT. Exec `&` has no
// arithmetic meaning for the verifier; the bit-vector solver proves the fact about the u32 t,
// and afterwards it is known. With 2^k - 1 as the mask, `& (2^k - 1)` is `% 2^k`.
proof fn r1_mask(t: u32)
    ensures
        (t & 15) as int == t % 16,
{
    // ? assert(t & 15 == t % 16);
    assert(t & 15 == t % 16) by (bit_vector);  // ◀ R1
}

// R2 · `assert((t >> 4) & 1 == (t / 16) % 2) by (bit_vector);` changes the CONTEXT the same way
// for a shift: `t >> k` is `t / 2^k`, so `(t >> 4) & 1` is bit 4 of t, the parity of t / 16.
proof fn r2_shift(t: u32)
    ensures
        ((t >> 4) & 1) as int == (t / 16) % 2,
{
    // ? assert((t >> 4) & 1 == (t / 16) % 2);
    assert((t >> 4) & 1 == (t / 16) % 2) by (bit_vector);  // ◀ R2
}

// R3 · from a truncated counter to its ghost mirror. bit_vector works on fixed-width integers
// only, so state the bit fact about the u32 c (R1), never about the nat g. The step from c to g
// is ordinary arithmetic the verifier does by itself: c == g % 2^32 and 16 divides 2^32, so
// c % 16 == g % 16 and (c / 16) % 2 == (g / 16) % 2.
proof fn r3_bridge(c: u32, g: nat)
    requires
        c == g % 0x1_0000_0000,
    ensures
        (c & 15) as int == g % 16,
{
    // ? assert(c % 16 == g % 16);
    // ? assert((c / 16) % 2 == (g / 16) % 2);
    assert(c & 15 == c % 16) by (bit_vector);  // ◀ R3
}

// R4 · `x.wrapping_add(1)` changes the GOAL LIST: no overflow goal, and the result is
// (x + 1) % 2^32. A wrapped counter keeps its mirror: from c == g % 2^32 the verifier gets
// c.wrapping_add(1) == (g + 1) % 2^32 by itself.
fn r4_wrap(c: u32, Ghost(g): Ghost<nat>) -> (d: u32)
    requires
        c == g % 0x1_0000_0000,
    ensures
        d == (g + 1) % 0x1_0000_0000,
{
    // ? let bad: u32 = c + 1;
    let mut d = c;
    d = d.wrapping_add(1);  // ◀ R4
    d
}

// R5 · `self.f = Ghost(e);` changes the CONTEXT: a Ghost field is spec state inside an exec
// struct, and after the assignment `self.f@ == e` is known. It costs nothing at run time. A
// method that advances the exec counter advances its ghost mirror in the same way.
impl Belt {
    fn spin(&mut self)
        requires
            old(self).t == old(self).t_g@ % 0x1_0000_0000,
        ensures
            final(self).t == final(self).t_g@ % 0x1_0000_0000,
            final(self).t_g@ == old(self).t_g@ + 1,
    {
        self.t = self.t.wrapping_add(1);
        self.t_g = Ghost(self.t_g@ + 1);  // ◀ R5
    }
}

// R6 · a `forall` in the context fires only at a term that matches its trigger. Here the
// trigger is `w[l % 16]`: a goal about w[hi % 16] matches it only with l = hi, outside the
// range. Mentioning w[(hi - 16) % 16] in an assert fires it at l = hi - 16, and the verifier
// then sees that (hi - 16) % 16 == hi % 16 by itself.
proof fn r6_instance(w: Seq<u16>, h: Seq<u16>, hi: int)
    requires
        w.len() == 16,
        16 <= hi <= h.len(),
        forall|l: int| hi - 16 <= l < hi ==> #[trigger] w[l % 16] == h[l],
    ensures
        w[hi % 16] == h[hi - 16],
{
    // ? assert(w[(hi - 1) % 16] == h[hi - 1]);
    assert(w[(hi - 16) % 16] == h[hi - 16]);  // ◀ R6
}

// R7 · `ensures r is Some <==> P` with `r is Some ==> r->0 == e` changes the GOAL LIST: every
// return proves both directions for the value it returns. `return None` needs !P, and
// `Some(x)` needs P and x == e. `r->0` is the payload of Some (unknown for None).
fn r7_pick(v: &Vec<u16>, i: usize) -> (r: Option<u16>)
    ensures
        r is Some <==> i < v.len(),
        r is Some ==> r->0 == v[i as int],
{
    if i >= v.len() { return None; }  // ◀ R7
    // ? return None;
    Some(v[i])
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: the plate in front, read from a Vec of 16 plates at index t & 15. The bridge
// lemma says that index is g % 16; without it the index is not even known to be below 16.
fn w1_front(plates: &Vec<u16>, t: u32, Ghost(g): Ghost<nat>) -> (p: u16)
    requires
        plates.len() == 16,
        t == g % 0x1_0000_0000,
    ensures
        p == plates[(g % 16) as int],
{
    proof { r3_bridge(t, g); }  // ◀ W1
    plates[(t & 15) as usize]
}

// W2 · R4 + R5 + R7: hand out the current turn number when the belt is ready, and advance;
// otherwise return None and change nothing.
impl Belt {
    fn w2_take(&mut self, ready: bool) -> (r: Option<u32>)
        requires
            old(self).t == old(self).t_g@ % 0x1_0000_0000,
        ensures
            final(self).t == final(self).t_g@ % 0x1_0000_0000,
            r is Some <==> ready,
            r is Some ==> r->0 == old(self).t && final(self).t_g@ == old(self).t_g@ + 1,
            r is None ==> final(self).t_g@ == old(self).t_g@,
    {
        if !ready { return None; }  // ◀ W2
        let t0 = self.t;
        self.t = self.t.wrapping_add(1);
        self.t_g = Ghost(self.t_g@ + 1);  // ◀ W2
        Some(t0)
    }
}

} // verus!
