/* Guide for H027 (Interval set: insert with coalescing).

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
  - From a terminal: `tools/check-file verus/hard/04_structs_view_type_invariants/H027_interval_set_insert_coalesce/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H027` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no intervals, no lo/hi pairs).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, loop
isolation (M037 R3), Vec and v@, Seq push/subrange, spec fn, proof fn, forall/exists), Rust
modules with private fields, impl View (E088), use_type_invariant (E089), writing a type invariant
(E090), and M059: an ISet<int> view built with ISet::new, a named membership predicate, and a
witness assert for an `exists`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A bus route is a Seq of legs, each a pair (from, to) of stop numbers (u32). serves(leg, x) says
// leg starts or ends at stop x. stops(s) is the ISet<int> of every stop some leg of s serves: an
// `exists` over the legs, like a view. ends(leg) is the ISet of the two stops of one leg.
pub open spec fn serves(leg: (u32, u32), x: int) -> bool {
    x == leg.0 || x == leg.1
}

pub open spec fn stops(s: Seq<(u32, u32)>) -> ISet<int> {
    ISet::new(|x: int| exists|i: int| 0 <= i < s.len() && #[trigger] serves(s[i], x))
}

pub open spec fn ends(leg: (u32, u32)) -> ISet<int> {
    ISet::new(|x: int| x == leg.0 || x == leg.1)
}

// ==== Part R ==================================================================================

// R1 · `assert forall|x: int| A.contains(x) == B.contains(x) by { … }` changes the GOAL: it proves
// two ISets equal one element at a time, and inside `by { }` x is a fixed integer, so a step can
// name a witness for that x (M059's witness assert). Plain `=~=` asks the same question but gives
// no place for the witness: when membership on one side is an `exists`, it fails.
proof fn r1_one_leg(leg: (u32, u32))
    ensures
        stops(seq![leg]) == ends(leg),
{
    // ? assert(stops(seq![leg]) =~= ends(leg));
    assert forall|x: int| stops(seq![leg]).contains(x) == ends(leg).contains(x) by {
        if ends(leg).contains(x) {
            assert(serves(seq![leg][0], x));  // ◀ R1
        }
    }
}

// R2 · `let i = choose|i: int| 0 <= i < s.len() && #[trigger] serves(s[i], x);` changes the CONTEXT:
// when an `exists` is KNOWN (here stops(s).contains(x)), choose names an index that satisfies its
// body, so i can be used in the next lines. Write the body exactly as the `exists` writes it. Here
// the witness for the longer route is the same index: s.push(leg)[i] is s[i].
proof fn r2_grow(s: Seq<(u32, u32)>, leg: (u32, u32))
    ensures
        stops(s).subset_of(stops(s.push(leg))),
{
    assert forall|x: int| stops(s).contains(x) implies stops(s.push(leg)).contains(x) by {
        // ? assert(exists|i: int| 0 <= i < s.len() && serves(s[i], x));
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] serves(s[i], x);
        assert(serves(s.push(leg)[i], x));  // ◀ R2
    }
}

// R3 · `assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));` changes the CONTEXT: a fact
// proved about `t.push(p)` is about that term only, and the verifier does not see by itself that
// the prefix one entry longer IS such a push. The `=~=` compares the two element by element;
// afterwards the push fact applies to the longer prefix. (The push fact here is W1's lemma below;
// any lemma stated on `t.push(p)` is used the same way.)
proof fn r3_prefix(s: Seq<(u32, u32)>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        stops(s.subrange(0, k + 1)) == stops(s.subrange(0, k)).union(ends(s[k])),
{
    w1_push(s.subrange(0, k), s[k]);
    // ? assert(stops(s.subrange(0, k).push(s[k])) == stops(s.subrange(0, k)).union(ends(s[k])));
    assert(s.subrange(0, k + 1) =~= s.subrange(0, k).push(s[k]));  // ◀ R3
}

// R4 · an equation between ISets in the context, `a.union(b) == c.union(e)`, is used only where one
// of its sides appears as a term. Proving a goal about a.union(b.union(d)) splits every union into
// its parts, so a.union(b) never appears, and the equation is never used. Asserting the goal's left
// side regrouped, `a.union(b.union(d)) == a.union(b).union(d)`, changes the CONTEXT: it puts the
// term a.union(b) in play, and the rest follows.
proof fn r4_regroup(a: ISet<int>, b: ISet<int>, c: ISet<int>, d: ISet<int>, e: ISet<int>)
    requires
        a.union(b) == c.union(e),
    ensures
        a.union(b.union(d)) == c.union(e.union(d)),
{
    // ? assert(a.union(b.union(d)) =~= c.union(e.union(d)));
    assert(a.union(b.union(d)) == a.union(b).union(d));  // ◀ R4
}

// R5 · a provenance invariant, `m == start || (0 < i && m == v[i - 1] + 1)`, changes the GOAL LIST:
// it says where a running value came from (its start value, or the entry it was last set from),
// so that after the loop a fact about that entry bounds it. A plain bound such as m <= t + 1 is
// kept by the loop too, but it is too weak for the ensures (it gives m <= v[i], not m < v[i]).
// Occupied seats v in a row, with a free seat between any two; m is the seat just after the last
// occupied seat that is at most t, or t if there is none. It lies before the next occupied seat.
fn r5_next_free(v: &Vec<u32>, t: u32) -> (r: (usize, u32))
    requires
        t < 0xFFFF_FFFF,
        forall|i: int, j: int| 0 <= i < j < v.len() ==> v[i] + 1 < v[j],
    ensures
        r.0 < v.len() ==> r.1 < v[r.0 as int],
{
    let mut i: usize = 0;
    let mut m: u32 = t;
    while i < v.len() && v[i] <= t
        invariant
            t < 0xFFFF_FFFF,
            i <= v.len(),
            m == t || (0 < i && m == v[i - 1] + 1),  // ◀ R5
        decreases v.len() - i,
    {
        m = v[i] + 1;
        i += 1;
    }
    // ? assert(i < v.len() ==> t < v[i as int]);
    (i, m)
}

// R6 · building a type-invariant value functionally: fill a local Vec, keep its invariant as a loop
// invariant (rising(out@)) together with a bound that links out to the next entry still to come
// (every entry of out is below houses[i]), and construct the struct once, after the loop. The two
// change the GOAL LIST (each pass keeps them), and the literal's goal `inv of the new value` is
// then the first one. The invariant of self, asked for before the loop, is forgotten inside the
// body (loop isolation): restate it too.
mod street {
    use vstd::prelude::*;

    // A Street: house numbers on one side of a street, strictly increasing along it.
    pub open spec fn rising(s: Seq<u32>) -> bool {
        forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
    }

    pub struct Street {
        houses: Vec<u32>,
    }

    impl Street {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            rising(self.houses@)
        }

        // The even-numbered houses, as a new Street.
        pub fn r6_even_side(&self) -> (r: Street) {
            proof { use_type_invariant(self); }
            let n = self.houses.len();
            let mut out: Vec<u32> = Vec::new();
            let mut i: usize = 0;
            while i < n
                invariant
                    n == self.houses.len(),
                    rising(self.houses@),  // ◀ R6
                    i <= n,
                    rising(out@),  // ◀ R6
                    i < n ==> forall|k: int| 0 <= k < out.len() ==> out[k] < self.houses[i as int],  // ◀ R6
                decreases n - i,
            {
                if self.houses[i] % 2 == 0 {
                    out.push(self.houses[i]);
                }
                i += 1;
            }
            assert(rising(out@));  // the literal's goal, inv of the new value, stated for the experiments
            Street { houses: out }
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: adding one leg to a route adds exactly its two stops. Prove the ISet equation
// pointwise (R1). Old stops: choose the index the known `exists` gives (R2) and assert it is a
// witness for the longer route too. The new leg's stops: the witness is the last index.
proof fn w1_push(s: Seq<(u32, u32)>, leg: (u32, u32))
    ensures
        stops(s.push(leg)) == stops(s).union(ends(leg)),
{
    let q = s.push(leg);
    assert forall|x: int| stops(q).contains(x) == stops(s).union(ends(leg)).contains(x) by {
        if stops(s).contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] serves(s[i], x);
            assert(serves(q[i], x));  // ◀ W1
        }
        if serves(leg, x) {
            assert(serves(q[s.len() as int], x));  // ◀ W1
        }
    }
}

// W2 · R3 + R4 + W1: a running union. A ghost set `seen` collects the stops of the legs scanned so
// far; next to a fixed set `home` (the depot), the invariant is the equation
// seen ∪ home == stops(v[0..i]) ∪ home, where v[0..i] (not Verus syntax) is v@.subrange(0, i), the
// first i legs. Each pass: W1 for the longer prefix through R3, then R4's regroup so that the old
// left side seen ∪ home appears; after the loop, v@.subrange(0, n) =~= v@.
fn w2_tally(v: &Vec<(u32, u32)>, depot: u32) -> (n: usize)
    ensures
        n == v.len(),
{
    let ghost home = ends((depot, depot));
    let ghost mut seen = ISet::<int>::empty();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            seen.union(home) == stops(v@.subrange(0, i as int)).union(home),
        decreases v.len() - i,
    {
        proof {
            assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v@[i as int]));  // ◀ W2
            w1_push(v@.subrange(0, i as int), v@[i as int]);  // ◀ W2
            assert(seen.union(ends(v@[i as int])).union(home) == seen.union(home).union(ends(v@[i as int])));  // ◀ W2
            seen = seen.union(ends(v@[i as int]));
        }
        i += 1;
    }
    assert(seen.union(home) == stops(v@).union(home)) by {
        assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W2
    }
    i
}

} // verus!
