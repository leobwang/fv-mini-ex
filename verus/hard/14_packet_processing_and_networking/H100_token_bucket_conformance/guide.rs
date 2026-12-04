/* Guide for H100 (Token bucket conformance).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H100_token_bucket_conformance/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H100` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a jar of marbles with a ghost
list of handfuls, and a sum of the large elements of a sequence: no time, no rate, no window).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, u64, Seq with s.len(), s[i],
s.push(x), s.drop_last(), recursive spec fns with decreases, lemma calls, struct methods with
&self, &mut self and old/final, Ghost<T> struct fields), and #[verifier::type_invariant] with
use_type_invariant (M051).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// big_sum(s, lo) = the sum of the elements of s that are >= lo. Like most recursive spec fns on
// sequences it peels off the LAST element.
pub open spec fn big_sum(s: Seq<int>, lo: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        big_sum(s.drop_last(), lo) + if s.last() >= lo { s.last() } else { 0 }
    }
}

// A jar holds n marbles and has room for cap. The ghost list `adds` records every handful ever
// put in (exec code never reads it). Its type invariant: the count fits, and it is the total of
// the handfuls (every handful is >= 0, so big_sum(.., 0) adds them all).
pub struct Jar {
    n: u64,
    cap: u64,
    adds: Ghost<Seq<int>>,
}

impl Jar {
    // R1 · `#[verifier::type_invariant]` on a spec fn changes the GOAL LIST: every struct literal
    // `Jar { .. }` (also `*self = Jar { .. }`) and every single field assignment is a goal, "inv
    // holds for this value". In exchange inv is true of every Jar there is, and
    // `use_type_invariant` (R2) hands it over as a fact. A conjunct that a function needs, and
    // that inv lacks, shows up as an error in that function.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.n <= self.cap  // ◀ R1
        &&& self.n == big_sum(self.adds@, 0)
        // ? &&& false
    }

    // An empty jar: n is 0 and big_sum of the empty list is 0, so its literal meets inv.
    fn empty(cap: u64) -> (j: Jar)
        ensures
            j.cap == cap,
            j.adds@ == Seq::<int>::empty(),
    {
        Jar { n: 0, cap, adds: Ghost(Seq::empty()) }
    }

    // R2 · `proof { use_type_invariant(&*self); }` in a `&mut self` method changes the CONTEXT:
    // inv of the current *self becomes known. Nothing else gives it; without it `cap - n` may
    // underflow. (In a `&self` method the line is `use_type_invariant(self)`.)
    fn r2_room(&mut self) -> (r: u64)
        ensures
            r == old(self).cap - old(self).n,
    {
        // ? assert(self.n <= self.cap);
        proof { use_type_invariant(&*self); }  // ◀ R2
        self.cap - self.n
    }
}

// ==== Part R ==================================================================================

// R3 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT. big_sum(s.push(x), lo) unfolds
// one level by itself into big_sum(s.push(x).drop_last(), lo) + (x or 0), but the verifier does
// not see that s.push(x).drop_last() is s. `=~=` compares the two element by element; afterwards
// the unfolded term is big_sum(s, lo).
proof fn r3_push(s: Seq<int>, x: int, lo: int)
    ensures
        big_sum(s.push(x), lo) == big_sum(s, lo) + if x >= lo { x } else { 0 },
{
    // ? assert(s.push(x).last() == x);
    assert(s.push(x).drop_last() =~= s);  // ◀ R3
}

// R4 · a recursive call `r4_none_big(s.drop_last(), lo);` in a proof fn changes the CONTEXT: it is
// the induction hypothesis, the lemma's ensures for the shorter sequence. The call needs the
// lemma's requires for s.drop_last(), and the verifier gets those from the forall over s (each
// s.drop_last()[i] is s[i]). Together with one unfolding of big_sum this proves the ensures for
// s. `decreases s.len()` makes the recursion well founded.
proof fn r4_none_big(s: Seq<int>, lo: int)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < lo,
    ensures
        big_sum(s, lo) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        r4_none_big(s.drop_last(), lo);  // ◀ R4
    }
}

// R5 · `assert(p * (c - a) == p * (b - a) + p * (c - b)) by (nonlinear_arith);` changes the CONTEXT.
// The ordinary solver treats a product of two variables as an opaque term: it does not
// distribute p over a difference. The nonlinear prover does, and afterwards the equation is known.
proof fn r5_split(p: int, a: int, b: int, c: int, x: int, y: int)
    requires
        x <= p * (b - a),
        y <= p * (c - b),
    ensures
        x + y <= p * (c - a),
{
    // ? assert(p * (c - a) == p * (b - a) + p * (c - b));
    assert(p * (c - a) == p * (b - a) + p * (c - b)) by (nonlinear_arith);  // ◀ R5
}

// R6 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL LIST: A and B are goals
// where the assert stands, and the nonlinear prover proves F from A, B and the types alone. It does
// not see the fn's requires, so a fact F needs (here 0 <= p) goes in the assert's own requires.
proof fn r6_grow(p: int, a: int, b: int, x: int)
    requires
        0 <= p,
        a <= b,
        x <= p * a,
    ensures
        x <= p * b,
{
    // ? assert(p * a <= p * b) by (nonlinear_arith);
    assert(p * a <= p * b) by (nonlinear_arith) requires 0 <= p, a <= b;  // ◀ R6
}

// R7 · `assert forall|lo: int| P(lo) implies Q(lo) by { … }` changes the CONTEXT: it proves Q for
// an arbitrary lo with P(lo) known, using the block (here one call of R3 at that lo), and then
// the forall is known. A lemma call outside the block would need a fixed lo. When the term you
// mark as the trigger has arithmetic in an argument (`lo + 1`), Verus does not choose it by
// itself: mark it with #[trigger].
proof fn r7_all(s: Seq<int>, x: int)
    ensures
        forall|lo: int| lo > x ==> #[trigger] big_sum(s.push(x), lo + 1) == big_sum(s, lo + 1),
{
    // ? assert forall|lo: int| lo > x implies big_sum(s.push(x), lo + 1) == big_sum(s, lo + 1) by { r3_push(s, x, lo + 1); }
    assert forall|lo: int| lo > x implies #[trigger] big_sum(s.push(x), lo + 1) == big_sum(s, lo + 1) by {
        r3_push(s, x, lo + 1);  // ◀ R7
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: put a handful of k marbles in the jar, when it fits. A lemma states that the
// NEW literal meets inv (its proof is R3 at lo = 0); the method asks for inv of the old jar (R2),
// tests the room without overflow, calls the lemma on the old value *self, and then assigns the
// whole struct at once. A single field assignment would re-check inv with the other fields still
// old, and fail.
proof fn w1_add_keeps(j: Jar, k: u64)
    requires
        j.inv(),
        j.n + k <= j.cap,
    ensures
        (Jar { n: (j.n + k) as u64, cap: j.cap, adds: Ghost(j.adds@.push(k as int)) }).inv(),
{
    r3_push(j.adds@, k as int, 0);  // ◀ W1
}

impl Jar {
    fn w1_add(&mut self, k: u64) -> (r: bool)
        ensures
            r == (old(self).n + k <= old(self).cap),
            r ==> final(self).adds@ == old(self).adds@.push(k as int),
            !r ==> final(self).adds@ == old(self).adds@,
    {
        proof { use_type_invariant(&*self); }  // ◀ W1
        if k <= self.cap - self.n {
            // ? let bad = Jar { n: self.n + k, cap: self.cap, adds: Ghost(self.adds@.push(k as int)) };
            proof { w1_add_keeps(*self, k); }
            *self = Jar { n: self.n + k, cap: self.cap, adds: Ghost(self.adds@.push(k as int)) };
            true
        } else {
            false
        }
    }
}

} // verus!
