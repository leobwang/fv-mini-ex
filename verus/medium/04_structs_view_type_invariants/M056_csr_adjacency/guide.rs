/* Guide for M056 (Compressed sparse row graph).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M056_csr_adjacency/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M056` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no vertices,
neighbors or boundaries).
Assumed: Verus basics (fn, requires/ensures, structs, Vec and v@, for loops with invariants,
spec fn, &mut self with old/final, overflow checks), and impl View with self@ (E088).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Stairs: the heights of a staircase's steps from the ground up, h[0] == 0, never going down.
struct Stairs {
    h: Vec<u64>,
}

impl Stairs {
    spec fn valid(&self) -> bool {
        &&& self.h.len() >= 1
        &&& self.h[0] == 0
        &&& forall|i: int, j: int| 0 <= i <= j < self.h.len() ==> self.h[i] <= self.h[j]
    }
}

// cartons(s, n): the first n cartons of eggs stored flat in s, six to a carton, so carton c is
// s[6c], ..., s[6c + 5] (each u16 is an egg's weight in decigrams).
spec fn cartons(s: Seq<u16>, n: nat) -> Seq<Seq<u16>> {
    Seq::new(n, |c: int| s.subrange(6 * c, 6 * c + 6))
}

// A Crate holds n cartons; its view is the list of cartons. No egg weighs 100 g or more.
struct Crate {
    n: usize,
    eggs: Vec<u16>,
}

impl View for Crate {
    type V = Seq<Seq<u16>>;

    closed spec fn view(&self) -> Seq<Seq<u16>> {
        cartons(self.eggs@, self.n as nat)
    }
}

impl Crate {
    spec fn valid(&self) -> bool {
        &&& self.eggs.len() == 6 * self.n
        &&& forall|e: int| 0 <= e < self.eggs.len() ==> self.eggs[e] < 1000
    }
}

// ==== Part R ==================================================================================

impl Stairs {
    // R1 · a validity `spec fn` (`valid` here, a plain spec fn, not a type invariant) written into
    // each method's contracts. In `ensures` it changes the GOAL LIST: every conjunct is a goal on
    // the value returned, here a literal. In `requires` it changes the CONTEXT: every conjunct is
    // known, and a pairwise `forall` such as "h never goes down" gives h[i] <= h[j] as soon as the
    // code reads both h[i] and h[j] (a `forall` over single entries fires on one read: R2's probe).
    fn r1_ground() -> (s: Stairs)
        ensures
            s.valid(),
            s.h.len() == 1,
    {
        let mut h: Vec<u64> = Vec::new();
        h.push(0);  // ◀ R1
        Stairs { h }
    }

    fn r1_rise(&self, i: usize) -> (r: u64)
        requires
            self.valid(),  // ◀ R1
            i + 1 < self.h.len(),
        ensures
            r == self.h[i + 1] - self.h[i as int],
    {
        // ? assert(self.h[i as int] <= self.h[self.h.len() - 1]);
        self.h[i + 1] - self.h[i]
    }
}

impl Crate {
    // R2 · a view built with `Seq::new(n, |c: int| …)` whose entries are `subrange`s changes the
    // CONTEXT: self@.len() is n, self@[c] is the closure at c (for 0 <= c < n only), and a
    // subrange s.subrange(a, b) has length b - a and entry k equal to s[a + k]. Nothing to write:
    // the probes show what is known.
    fn r2_weight(&self, c: usize, k: usize) -> (r: u16)
        requires
            self.valid(),
            c < self@.len(),
            k < 6,
        ensures
            r == self@[c as int][k as int],
    {
        // ? assert(self@.len() == self.n);
        // ? assert(self@[c as int].len() == 6);
        // ? assert(self@[c as int][k as int] == self.eggs[6 * c + k]);
        // ? assert(self@[self.n as int].len() == 6);
        // ? assert(self.eggs[6 * c + k] < 1000);
        self.eggs[6 * c + k]
    }
}

// R3 · a copy loop changes the GOAL LIST through its invariant: "w so far is the old w followed
// by the first i entries of src", `w@ == old(w)@ + src@.subrange(0, i as int)`. One push keeps
// it (the subrange grows by one), and at i == src.len() the subrange is all of src.
fn r3_append(w: &mut Vec<u16>, src: &Vec<u16>)
    ensures
        final(w)@ == old(w)@ + src@,
{
    for i in 0..src.len()
        invariant
            w@ == old(w)@ + src@.subrange(0, i as int),  // ◀ R3
    {
        w.push(src[i]);
        // ? assert(w@ == old(w)@ + src@.subrange(0, i + 1));
    }
    // ? assert(src@.subrange(0, src.len() as int) == src@);
}

// R4 · an equality between two Seq<Seq<…>> changes the GOAL: Verus compares the outer
// sequences entry by entry, but it does not compare two entries (themselves Seqs) element by
// element. Each inner equality needs its own `=~=`: an `assert forall … implies … =~= … by {}`
// for the rows that stay, and one assert for a new row. The rows that stay lie inside s, so
// (s + t).subrange(…) is s.subrange(…) there.
proof fn r4_keep(s: Seq<u16>, t: Seq<u16>, n: nat)
    requires
        s.len() == 6 * n,
        t.len() == 6,
    ensures
        cartons(s + t, n + 1) == cartons(s, n).push(t),
{
    // ? assert(cartons(s + t, n + 1) =~= cartons(s, n).push(t));
    // ? assert forall|c: int| 0 <= c < n implies #[trigger] cartons(s + t, n + 1)[c] == cartons(s, n)[c] by {}
    assert forall|c: int| 0 <= c < n implies #[trigger] cartons(s + t, n + 1)[c] =~= cartons(s, n)[c] by {}  // ◀ R4
    assert(cartons(s + t, n + 1)[n as int] =~= t);  // ◀ R4
}

// ==== Part W ==================================================================================

impl Crate {
    // W1 · R3 + R4 (+ R1): add one carton, given as six weights in src. Copy src onto the end of
    // eggs (R3), count the carton, then prove the view row by row (R4): the old cartons lie in
    // the old part of eggs, and the new one is src. valid in the `ensures` (R1) needs only the
    // invariant: it says which weights eggs holds, and each one is under 1000.
    fn w1_add_carton(&mut self, src: &Vec<u16>)
        requires
            old(self).valid(),
            src.len() == 6,
            forall|k: int| 0 <= k < src.len() ==> src[k] < 1000,  // ◀ W1
        ensures
            final(self).valid(),
            final(self)@ == old(self)@.push(src@),
    {
        for i in 0..src.len()
            invariant
                self.eggs@ == old(self).eggs@ + src@.subrange(0, i as int),  // ◀ W1
        {
            self.eggs.push(src[i]);
        }
        // ? assert(self.n == old(self).n);
        // ? assert(forall|e: int| 0 <= e < self.eggs.len() ==> self.eggs[e] < 1000);
        self.n = self.n + 1;
        assert forall|c: int| 0 <= c < old(self)@.len() implies #[trigger] self@[c] =~= old(self)@[c] by {}  // ◀ W1
        assert(self@[old(self)@.len() as int] =~= src@);  // ◀ W1
    }
}

} // verus!
