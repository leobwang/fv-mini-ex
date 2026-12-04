/* Guide for M059 (Interval set: membership and validation).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M059_interval_set_membership/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M059` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no intervals, no lo/hi pairs),
  on a question the exercise does not ask.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, forall/exists), Rust modules (`mod m { pub ... }`, private fields), impl
View and `self@` (E088), use_type_invariant (E089) and writing a type invariant (E090).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A pantry Shelf holds jars, each a pair (label, count) of u32, in a private Vec of `mod pantry`.
// stocks(j, x) says jar j has label x and is not empty. The Shelf's view is the ISet<int> of the
// labels it has in stock: ISet::new(|x| P(x)) is the set of every int x with P(x), and
// s@.contains(y) is P(y). shelf_ok(s) is the type invariant: no empty jar sits on the shelf, and
// the labels strictly increase along it (for every pair of positions i < j).
mod pantry {
    use vstd::prelude::*;

    pub open spec fn stocks(j: (u32, u32), x: int) -> bool {
        j.0 == x && 0 < j.1
    }

    pub open spec fn shelf_ok(s: Seq<(u32, u32)>) -> bool {
        &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].1 > 0
        &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i].0 < #[trigger] s[j].0
    }

    pub struct Shelf {
        jars: Vec<(u32, u32)>,
    }

    impl View for Shelf {
        type V = ISet<int>;

        closed spec fn view(&self) -> Self::V {
            ISet::new(|x: int| exists|i: int| 0 <= i < self.jars.len() && #[trigger] stocks(self.jars@[i], x))
        }
    }

    impl Shelf {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            shelf_ok(self.jars@)
        }

        // ==== Part R ==========================================================================

        // R1 · `assert(stocks(s[i], x));` changes the CONTEXT: it puts the term stocks(s[i], x) in
        // play, and the view's `exists|i| … stocks(s[i], x)` is proved only from such a term (its
        // trigger). The bounds of jar i, known on their own, do not prove the `exists`: the
        // verifier needs an index, and it looks for one only among stocks terms, because the view
        // marks the named test as the trigger. (This fn is not `pub`, so its contract may mention
        // the field.)
        fn r1_has_jar(&self, i: usize)
            requires
                i < self.jars.len(),
                self.jars@[i as int].1 > 0,
            ensures
                self@.contains(self.jars@[i as int].0 as int),
        {
            // ? assert(self@.contains(self.jars@[i as int].0 as int));
            assert(stocks(self.jars@[i as int], self.jars@[i as int].0 as int));  // ◀ R1
        }

    }

    // R2 · a loop invariant "nothing among the first i matches", `forall|k| 0 <= k < i ==> !P(k)`,
    // changes the GOAL LIST: it must hold before the loop and after each pass, and after the loop
    // (i == s.len()) it rules out every k, which proves `!exists|k| P(k)` at the final `false`. The
    // `true` branch needs no witness here: its test `s[i].1 >= q` is already a term of the `exists`
    // (the trigger `s@[k].1`), unlike R1's stocks.
    fn r2_any_full(s: &Vec<(u32, u32)>, q: u32) -> (r: bool)
        ensures
            r <==> exists|k: int| 0 <= k < s.len() && #[trigger] s@[k].1 >= q,
    {
        let mut i: usize = 0;
        while i < s.len()
            invariant
                i <= s.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] s@[k].1 < q,  // ◀ R2
            decreases s.len() - i,
        {
            if s[i].1 >= q {
                return true;
            }
            i += 1;
        }
        false
    }

    impl Shelf {
        // R3 · `proof { use_type_invariant(self); }` changes the CONTEXT: shelf_ok(self.jars@)
        // becomes known, with both foralls in it. Before the line nothing is known about the
        // entries of the Vec, although every Shelf satisfies shelf_ok. Here the first jar's count
        // is not 0. (This fn is not `pub`, so its `requires` may mention the field.)
        fn r3_first_count(&self) -> (c: u32)
            requires
                self.jars.len() > 0,
            ensures
                c > 0,
        {
            // ? assert(self.jars@[0].1 > 0);
            proof { use_type_invariant(self); }  // ◀ R3
            // ? assert(self.jars.len() >= 2 ==> self.jars@[0].0 < self.jars@[1].0);
            self.jars[0].1
        }

    }

    // R4 · a validation scan: check at run time what the invariant states, and keep what has been
    // checked as loop invariants, restricted to the first i entries. They change the GOAL LIST
    // (kept by each pass) and give the invariant itself at i == v.len(). A `return false` at a
    // failed check needs nothing: the entry that failed is a counterexample to shelf_ok(v@). The
    // check compares neighbours only; here that is enough, because the term v@[i - 1].0 of the
    // neighbour check is all the pairwise invariant needs to reach entry i.
    fn r4_all_ok(v: &Vec<(u32, u32)>) -> (ok: bool)
        ensures
            ok <==> shelf_ok(v@),
    {
        let mut i: usize = 0;
        while i < v.len()
            invariant
                i <= v.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] v@[k].1 > 0,  // ◀ R4
                forall|k: int, l: int| 0 <= k < l < i ==> #[trigger] v@[k].0 < #[trigger] v@[l].0,  // ◀ R4
            decreases v.len() - i,
        {
            if v[i].1 == 0 {
                return false;
            }
            if i > 0 && v[i - 1].0 >= v[i].0 {
                return false;
            }
            i += 1;
        }
        true
    }

    impl Shelf {
        // R4 (continued) · a struct literal adds the goal inv of the new value. Build a Shelf
        // only on the branch where the check of r4_all_ok (above) succeeded; there its
        // `ensures` says shelf_ok(v@), which is inv. On the other branch the same `ensures` gives
        // !shelf_ok(v@). This fn is not `pub`, so it may mention the field.
        fn r4_from_list(v: Vec<(u32, u32)>) -> (r: Option<Shelf>)
            ensures
                r matches Some(s) ==> s.jars@ == v@,
                r is None ==> !shelf_ok(v@),
        {
            // ? return Some(Shelf { jars: v });
            if r4_all_ok(&v) {
                Some(Shelf { jars: v })
            } else {
                None
            }
        }

    }

    // R5 · a `forall` in the context is used only at terms that appear (its trigger). Mentioning a
    // term, here with an assert that is true by itself, changes the CONTEXT: it lets the forall
    // fire there. Volumes of an encyclopedia: volume k holds pages s[k].0 to s[k].1. The first
    // n - 1 volumes are in page order pairwise, and volume n - 1 starts after volume n - 2 ends.
    // Then every earlier volume ends before volume n - 1 starts, through volume n - 2:
    // s[k].1 < s[n - 2].0 <= s[n - 2].1 < s[n - 1].0. The pairwise fact at (k, n - 2) has the
    // trigger s[k].1 and s[n - 2].0, and nothing mentions s[n - 2].0 until the step does.
    proof fn r5_volumes(s: Seq<(u32, u32)>, n: int)
        requires
            2 <= n <= s.len(),
            forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].0 <= s[k].1,
            forall|k: int, l: int| 0 <= k < l < n - 1 ==> #[trigger] s[k].1 < #[trigger] s[l].0,
            s[n - 2].1 < s[n - 1].0,
        ensures
            forall|k: int| 0 <= k < n - 1 ==> #[trigger] s[k].1 < s[n - 1].0,
    {
        // ? assert(s[0].1 < s[n - 1].0);
        assert(s[n - 2].0 <= s[n - 2].1);  // ◀ R5
    }

    impl Shelf {
        // ==== Part W ==========================================================================

        // W1 · R3 + R1: does the shelf stock two different labels? With the invariant (R3), the
        // answer is "at least two jars". For `true` the `exists|a, b|` needs a witness pair: R1's
        // stocks assert for jars 0 and 1 proves that each label is in the view, and one more
        // assert names both memberships, the terms the outer `exists` is proved from. Labels
        // increase, so the two differ. For `false` (at most one jar) nothing needs a line: every
        // label in stock is the first jar's.
        pub fn w1_two_labels(&self) -> (r: bool)
            ensures
                r <==> exists|a: int, b: int| self@.contains(a) && self@.contains(b) && a < b,
        {
            proof { use_type_invariant(self); }  // ◀ W1
            if self.jars.len() < 2 {
                false
            } else {
                assert(stocks(self.jars@[0], self.jars@[0].0 as int));  // ◀ W1
                assert(stocks(self.jars@[1], self.jars@[1].0 as int));  // ◀ W1
                assert(self@.contains(self.jars@[0].0 as int) && self@.contains(self.jars@[1].0 as int));  // ◀ W1
                true
            }
        }
    }
}

} // verus!
