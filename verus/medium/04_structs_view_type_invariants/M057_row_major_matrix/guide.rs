/* Guide for M057 (Row-major matrix).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M057_row_major_matrix/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M057` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no matrix, no rows or columns).
Assumed: Verus basics (fn, requires/ensures, structs, Vec and v@, spec fn, proof fn, proof { }
blocks, &mut self with old/final, assert forall), Rust modules (`mod m { pub ... }`, private
fields), impl View (E088) and use_type_invariant (E089).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Lot is a parking lot of n spaces, in private fields of `mod lot`: cars[k] is the plate number
// parked in space k (0 for a free space). Its type invariant says there is one entry per space;
// its view is the Seq of plates. size() is the number of spaces.
// times(n, m) (below the module) is a times table: n lines of m numbers, line a holding a * 0,
// a * 1, …, a * (m - 1).
mod lot {
    use vstd::prelude::*;

    pub struct Lot {
        n: usize,
        cars: Vec<u32>,
    }

    impl View for Lot {
        type V = Seq<u32>;

        closed spec fn view(&self) -> Seq<u32> {
            self.cars@
        }
    }

    impl Lot {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.cars.len() == self.n
        }

        pub closed spec fn size(self) -> int {
            self.n as int
        }

        // ==== Part R ==============================================================================

        // R1 · `vec![x; n]` changes the CONTEXT: afterwards the Vec has length n and every entry
        // is x. A struct literal checks inv on its own fields only: here n is the Vec's length,
        // so the literal is valid whatever the Vec holds, and the ensures need R1's facts. With a
        // field that the Vec's length does not match, the literal itself fails.
        pub fn r1_empty(n: usize) -> (l: Lot)
            ensures
                l.size() == n,
                l@ == Seq::new(n as nat, |k: int| 0u32),
        {
            let mut cars: Vec<u32> = Vec::new();
            cars = vec![0u32; n];  // ◀ R1
            // ? let bad = Lot { n, cars: Vec::new() };
            Lot { n: cars.len(), cars }
        }
    }

    // R2 · `assert(s =~~= t);` (deep extensionality) changes the CONTEXT: it compares two nested
    // sequences element by element at BOTH levels, and afterwards s == t is known. A plain `==`
    // (or `=~=`) between two Seq<Seq<…>> compares only the outer level: the lines s[w] and t[w]
    // must then be equal as values, which is not known even when every entry agrees. Here s is a
    // planner of n weeks of 7 days, every entry 0.
    proof fn r2_planner(s: Seq<Seq<u8>>, n: nat)
        requires
            s.len() == n,
            forall|w: int| 0 <= w < n ==> #[trigger] s[w].len() == 7,
            forall|w: int, d: int| 0 <= w < n && 0 <= d < 7 ==> #[trigger] s[w][d] == 0,
        ensures
            s == Seq::new(n, |w: int| Seq::new(7, |d: int| 0u8)),
    {
        // ? assert(s =~= Seq::new(n, |w: int| Seq::new(7, |d: int| 0u8)));
        assert(s =~~= Seq::new(n, |w: int| Seq::new(7, |d: int| 0u8)));  // ◀ R2
    }

    // R3 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL LIST, then the CONTEXT:
    // each A is a goal at that point, then F is proved from A alone, with the reasoning about
    // products (x * y) that Verus otherwise does not do; afterwards F is known. Without it,
    // bounds on p and q do not bound p * q. The function's own `requires` are not visible
    // inside: restate them after `requires`. Here p pallets of q boxes fit in a truck for a
    // pallets of b boxes.
    proof fn r3_pallets(p: int, q: int, a: int, b: int)
        requires
            0 <= p <= a,
            0 <= q <= b,
        ensures
            p * q <= a * b,
    {
        // ? assert(p * q <= a * b);
        // ? assert(p * q <= a * b) by (nonlinear_arith);
        assert(p * q <= a * b) by (nonlinear_arith) requires 0 <= p <= a, 0 <= q <= b;  // ◀ R3
    }

    impl Lot {
        // R4 · `proof { use_type_invariant(self); }` changes the CONTEXT (E089): from that line
        // on, inv of self is known. Here it ties the Vec's length to the field n, so an index
        // below size() is in bounds. Before it, nothing links the two fields.
        pub fn r4_plate(&self, k: usize) -> (p: u32)
            requires
                k < self.size(),
            ensures
                p == self@[k as int],
        {
            proof { use_type_invariant(self); }  // ◀ R4
            self.cars[k]
        }

        // R5 · an IndexMut write on a field, `self.cars[k] = p;`, in a `&mut self` method,
        // changes the CONTEXT: afterwards self@ is the old one with position k replaced by p. It
        // is allowed under a type invariant that mentions only the Vec's LENGTH: Verus checks inv
        // at the end of the call to vec_index_mut, before the store, and the length does not
        // change. That check needs
        // inv of the old value, so ask first with `use_type_invariant(&*self)` (E089). A method
        // call that takes `&mut` of a field, such as `self.cars.set(k, p)`, is rejected outright.
        pub fn r5_park(&mut self, k: usize, p: u32)
            requires
                k < old(self).size(),
            ensures
                final(self).size() == old(self).size(),
                final(self)@ == old(self)@.update(k as int, p),
        {
            // ? self.cars[k] = p;
            proof { use_type_invariant(&*self); }
            // ? self.cars.set(k, p);
            self.cars[k] = p;  // ◀ R5
        }
    }

    // R6 · nonlinear_arith also proves an EQUALITY from equalities, which changes the CONTEXT as
    // R3 does. Splitting a count into q full packs of w and r loose items (r < w) is unique: two
    // splits with the same total have the same q, and then the same r (that part is linear).
    proof fn r6_packs(q1: int, r1: int, q2: int, r2: int, w: int)
        requires
            0 <= r1 < w,
            0 <= r2 < w,
            q1 * w + r1 == q2 * w + r2,
        ensures
            q1 == q2,
            r1 == r2,
    {
        // ? assert(q1 == q2);
        assert(q1 == q2) by (nonlinear_arith) requires 0 <= r1 < w, 0 <= r2 < w, q1 * w + r1 == q2 * w + r2;  // ◀ R6
    }
}

pub open spec fn times(n: nat, m: nat) -> Seq<Seq<int>> {
    Seq::new(n, |a: int| Seq::new(m, |b: int| a * b))
}

// ==== Part W ==================================================================================

// W1 · assert forall over two indices + R3 in its body: every entry of the times table is below
// n * m. The trigger is the nested read `times(n, m)[a][b]`, the term the ensures mentions, so
// the fact proved is found again wherever an entry is read. In the body, the entry is a * b
// (times is open, and vstd's axioms for Seq::new give a Seq::new's length and entries), and the
// bound on that product is R3's job.
proof fn w1_table(n: nat, m: nat)
    ensures
        forall|a: int, b: int| 0 <= a < n && 0 <= b < m ==> #[trigger] times(n, m)[a][b] < n * m,
{
    assert forall|a: int, b: int| 0 <= a < n && 0 <= b < m implies #[trigger] times(n, m)[a][b] < n * m by {
        // ? assert(times(n, m)[a][b] == a * b);
        assert(a * b < n * m) by (nonlinear_arith) requires 0 <= a < n, 0 <= b < m;  // ◀ W1
    }
}

} // verus!
