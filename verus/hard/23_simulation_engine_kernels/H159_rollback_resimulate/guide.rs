/* Guide for H159 (Rollback netcode: a late input gives the state as if it had been known).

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
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H159_rollback_resimulate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H159` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no snapshots, no corrections).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, Seq, spec fn,
proof fn, &mut self with old/final, forall, `assert forall|x| .. implies .. by { }`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A water tank of 100 litres. add(l, c): the level after pouring c litres on level l (the rest
// spills). fill(l0, s): the level after the cups s[0], s[1], ..., starting from l0. Like most
// recursive spec fns on sequences it peels off the LAST cup.
spec fn add(l: u32, c: u8) -> u32 {
    if l + c > 100 { 100 } else { (l + c) as u32 }
}

fn pour(l: u32, c: u8) -> (r: u32)
    ensures
        r == add(l, c),
{
    let t = l as u64 + c as u64;
    if t > 100 { 100 } else { t as u32 }
}

spec fn fill(l0: u32, s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 { l0 } else { add(fill(l0, s.drop_last()), s.last()) }
}

// A weather station: it has room for the last 4 temperatures only, and counts all of them (n).
// all is ghost: every temperature since the start.
struct Station {
    last: [i16; 4],
    n: u64,
    all: Ghost<Seq<i16>>,
}

// ==== Part R ==================================================================================

// R1 · `a[i] = x` on an array `[T; N]` changes the GOAL LIST (i < N) and then the CONTEXT: slot i
// holds x, the other slots are unchanged. With i = n % 4 the index goal is free, and measurement
// number n goes to slot n % 4: a ring. The length N is part of the type, so nothing about it has
// to be stated.
fn r1_slot(a: &mut [i16; 4], n: u64, x: i16)
    ensures
        final(a)@[n as int % 4] == x,
        forall|k: int| 0 <= k < 4 && k != n as int % 4 ==> final(a)@[k] == old(a)@[k],
{
    let i = (n % 4) as usize;
    // ? assert(i == n as int % 4);
    // ? a[n as usize] = x;
    a[i] = x;  // ◀ R1
}

impl Station {
    // R2 · a `Ghost<T>` field changes the CONTEXT when a `proof` block assigns it: `self.all@ = e;`.
    // Until then it keeps its old value, whatever the exec fields do. It is the only complete
    // record here, and compiled code cannot read it.
    fn r2_count(&mut self, x: i16)
        requires
            old(self).n < 1000,
        ensures
            final(self).n == old(self).n + 1,
            final(self).all@ == old(self).all@.push(x),
    {
        self.n = self.n + 1;
        // ? assert(self.all@ == old(self).all@);
        proof { self.all@ = self.all@.push(x); }  // ◀ R2
    }

    // R3 · the invariant of a ring is a `forall` over a WINDOW of measurement numbers g, not over
    // slots: "the measurement g, for each of the last 4, is in slot g % 4". It changes the GOAL LIST
    // of every method: give ok() back. The lower end of the window is what makes that possible:
    // measurement n overwrites measurement n - 4, which leaves the window at the same moment.
    spec fn ok(&self) -> bool {
        &&& self.all@.len() == self.n
        &&& forall|g: int|
            0 <= g < self.n
            && self.n - 4 <= g  // ◀ R3
            ==> self.last[#[trigger] (g % 4)] == self.all@[g]
    }
}

fn r3_new() -> (s: Station)
    ensures
        s.n == 0,
        s.ok(),
{
    Station { last: [0i16; 4], n: 0, all: Ghost(Seq::empty()) }
}

// R4 · the TRIGGER of a `forall` fact decides at which g the verifier uses it: at every g for which
// a term of the trigger's shape appears, and nowhere else. ok()'s trigger is g % 4, so the fact about
// measurement n - 4 needs the term (n - 4) % 4. The code computes n % 4: the same slot, another term.
fn r4_oldest(s: &Station) -> (x: i16)
    requires
        s.ok(),
        s.n >= 4,
    ensures
        x == s.all@[s.n - 4],
{
    assert((s.n - 4) % 4 == s.n % 4);  // ◀ R4
    s.last[(s.n % 4) as usize]
}

// R4, continued · without a mark Verus picks the trigger itself, and it avoids arithmetic such as
// g % 8. Here it picks s[g], and one use leads to the next: the fact at g mentions fill(l0, s.take(g)),
// whose unfolding reads the last cup, s[g - 1], so the fact is used at g - 1, and so on through the
// window. With 8 slots that is already more than the verifier's budget. So mark the slot yourself.
fn r4_mark(p: &[u32; 8], l0: Ghost<u32>, s: Ghost<Seq<u8>>, l: u32, f: u64) -> (r: u32)
    requires
        f < s@.len(),
        s@.len() - f <= 8,
        l == fill(l0@, s@),
        forall|g: int| 0 <= g < s@.len() && s@.len() - 8 <= g ==>
            #[trigger]  // ◀ R4
            p[g % 8] == fill(l0@, s@.take(g)) && s@[g] <= 9,
    ensures
        r == fill(l0@, s@.take(f as int)),
{
    p[(f % 8) as usize]
}

// R5 · `assert(s.push(c).drop_last() =~= s);` changes the CONTEXT. fill(l0, s.push(c)) unfolds to a
// call on s.push(c).drop_last(). The verifier does not see by itself that this is s: `=~=` makes it
// compare the two element by element.
proof fn r5_one_more(l0: u32, s: Seq<u8>, c: u8)
    ensures
        fill(l0, s.push(c)) == add(fill(l0, s), c),
{
    // ? assert(fill(l0, s.push(c)) == add(fill(l0, s.push(c).drop_last()), c));
    assert(s.push(c).drop_last() =~= s);  // ◀ R5
}

// R6 · `s.take(g)` is the first g elements. Two different sequences can have the same first g
// elements, and then fill of both prefixes is equal, however fill is defined: no induction. The
// step is to say that the two PREFIXES are equal, with `=~=`.
proof fn r6_same_prefix(l0: u32, s: Seq<u8>, c: u8, g: int)
    requires
        0 <= g <= s.len(),
    ensures
        fill(l0, s.push(c).take(g)) == fill(l0, s.take(g)),
{
    assert(s.push(c).take(g) =~= s.take(g));  // ◀ R6
}

// R7 · a lemma speaks about one g. To use it for every g, wrap the call: `assert forall|g| R(g)
// implies Q(g) by { lemma(g); }` puts the `forall` in the CONTEXT. It needs a trigger as well: a
// term that appears where you will use the fact. Here the goal mentions levels[g].
proof fn r7_for_all(levels: Seq<u32>, l0: u32, s: Seq<u8>, c: u8)
    requires
        levels.len() == s.len(),
        forall|g: int| 0 <= g < s.len() ==> #[trigger] levels[g] == fill(l0, s.take(g)),
    ensures
        forall|g: int| 0 <= g < s.len() ==> #[trigger] levels[g] == fill(l0, s.push(c).take(g)),
{
    assert forall|g: int| 0 <= g < s.len() implies #[trigger] levels[g] == fill(l0, s.push(c).take(g)) by { r6_same_prefix(l0, s, c, g); }  // ◀ R7
}

impl Station {
    // R8 · a loop forgets only what its body assigns. This one assigns self.last, so everything
    // about self.last must be in the invariant. The other fields of self stay known AFTER the loop
    // without an invariant. INSIDE the body, facts from before the loop are not known (loop
    // isolation), also about those fields.
    fn r8_clear(&mut self)
        requires
            old(self).n == 9,
        ensures
            final(self).last@ =~= seq![0i16, 0, 0, 0],
            final(self).n == 9,
            final(self).all@ == old(self).all@,
    {
        for k in 0..4usize
            invariant
                forall|j: int| 0 <= j < k ==> self.last[j] == 0,  // ◀ R8
        {
            // ? assert(self.n == 9 && k < 4);
            self.last[k] = 0;
        }
        // ? assert(self.n == 9);
    }

    // ==== Part W ==============================================================================

    // W1 · R1 + R2 + R3: record the next measurement. The exec part writes the slot and counts, the
    // proof part extends the record, and ok() comes back by itself: for g < n the slot g % 4 was
    // not written, because g is less than 4 away from n.
    fn w1_record(&mut self, x: i16)
        requires
            old(self).ok(),
            old(self).n < u64::MAX,
        ensures
            final(self).all@ == old(self).all@.push(x),
            final(self).ok(),
    {
        let i = (self.n % 4) as usize;
        self.last[i] = x;  // ◀ W1
        self.n = self.n + 1;  // ◀ W1
        proof { self.all@ = self.all@.push(x); }  // ◀ W1
    }
}

// W2 · R5 + R6: carry on from the middle. l is the level after the first f cups. Pour the others,
// one per pass. The invariant names the prefix that is already in the tank.
fn w2_resume(l0: Ghost<u32>, l: u32, f: usize, v: &Vec<u8>) -> (r: u32)
    requires
        f <= v.len(),
        l == fill(l0@, v@.take(f as int)),
    ensures
        r == fill(l0@, v@),
{
    let mut r = l;
    for k in f..v.len()
        invariant
            r == fill(l0@, v@.take(k as int)),  // ◀ W2
    {
        r = pour(r, v[k]);
        proof { r5_one_more(l0@, v@.take(k as int), v[k as int]); }  // ◀ W2
        assert(v@.take(k + 1) =~= v@.take(k as int).push(v[k as int]));  // ◀ W2
    }
    // ? assert(r == fill(l0@, v@));
    assert(v@.take(v.len() as int) =~= v@);  // ◀ W2
    r
}

} // verus!
