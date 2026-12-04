/* Guide for H023 (Editor with an undo log).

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
  - From a terminal: `tools/check-file verus/hard/04_structs_view_type_invariants/H023_undo_log_ghost_history/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H023` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no text, no log, no history).
Assumed: Verus basics (fn, requires/ensures, structs and enums, Vec and v@, Seq, spec fn, proof fn,
proof { } blocks, &mut self with old/final, forall), and impl View with self@ (E088).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Lift stops at floors 0 to 255. `floor` is where it is now; the ghost field `stops` records
// every floor it has stopped at, first stop first. Between two stops it moves exactly one floor:
// climbs(h) says every two neighbouring stops of h are adjacent floors.
spec fn adjacent(a: u8, b: u8) -> bool {
    a + 1 == b || b + 1 == a
}

spec fn climbs(h: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < h.len() - 1 ==> adjacent(h[k], #[trigger] h[k + 1])
}

struct Lift {
    floor: u8,
    stops: Ghost<Seq<u8>>,
}

// A tray holds cups, each a byte (its size), the top cup last. A Tidy is one thing a waiter does
// to a tray: take the top cup off, or empty cup i (its size becomes 0). fits(s, t) says t can be
// done to tray s; tidied(s, t) is the tray afterwards. undone(now, before) says taking the top cup
// off `now` gives `before`.
enum Tidy {
    TakeTop,
    Empty(usize),
}

spec fn fits(s: Seq<u8>, t: Tidy) -> bool {
    match t {
        Tidy::TakeTop => s.len() > 0,
        Tidy::Empty(i) => i < s.len(),
    }
}

spec fn tidied(s: Seq<u8>, t: Tidy) -> Seq<u8> {
    match t {
        Tidy::TakeTop => s.drop_last(),
        Tidy::Empty(i) => s.update(i as int, 0),
    }
}

spec fn undone(now: Seq<u8>, before: Seq<u8>) -> bool {
    tidied(now, Tidy::TakeTop) == before
}

// A Tray remembers, as ghost state, how it looked before its newest cup went on.
struct Tray {
    cups: Vec<u8>,
    before: Ghost<Seq<u8>>,
}

// ==== Part R ==================================================================================

impl Lift {
    // R1 · a `Ghost<T>` field changes the CONTEXT only when you assign it: `self.g = Ghost(e)`
    // makes `self.g@ == e` known, and until then `self.g@` keeps its old value. `e` is spec code
    // (it may use `@`, old(self), int), and nothing of it is compiled. Exec code cannot read it.
    fn r1_go(&mut self, f: u8)
        ensures
            final(self).floor == f,
            final(self).stops@ == old(self).stops@.push(f),
    {
        self.floor = f;
        // ? assert(self.stops@ == old(self).stops@);
        self.stops = Ghost(self.stops@.push(f));  // ◀ R1
    }

    // R2 · a well-formedness spec fn `wf` (required as old(self).wf(), ensured as final(self).wf())
    // changes the GOAL LIST of every method: give wf back at the end. Its conjuncts tie the ghost
    // record to the exec fields. A forall over the record (climbs) is kept by a push for the old
    // entries without help; the new pair needs the link "the last stop is the floor".
    spec fn wf(&self) -> bool {
        &&& self.stops@.len() > 0
        &&& self.stops@.last() == self.floor  // ◀ R2
        &&& climbs(self.stops@)
    }

    fn r2_up(&mut self)
        requires
            old(self).wf(),
            old(self).floor < 255,
        ensures
            final(self).wf(),
            final(self).floor == old(self).floor + 1,
    {
        self.floor = self.floor + 1;
        self.stops = Ghost(self.stops@.push(self.floor));
        // ? assert(self.stops@[0] == old(self).stops@[0]);
    }
}

// R3 · a `forall` is used only where a term of its trigger's shape appears. climbs's trigger is
// `h[k + 1]`, so `h.last()` or `h[h.len() - 1]` does not fire it; naming k and writing `h[k + 1]`
// does. That changes the CONTEXT: the forall's body at that k becomes known.
proof fn r3_last_pair(h: Seq<u8>)
    requires
        h.len() >= 2,
        climbs(h),
    ensures
        adjacent(h[h.len() - 2], h.last()),
{
    let k = h.len() - 2;
    // ? assert(adjacent(h[h.len() - 2], h.last()));
    assert(h[k + 1] == h.last());  // ◀ R3
}

// R4 · `assert(a =~= b);` changes the CONTEXT: a == b becomes known, compared element by element.
// A `==` between sequences written directly in an ensures gets that comparison by itself; one
// that sits inside a spec fn (undone here, a wf conjunct in general) does not.
proof fn r4_put_back(s: Seq<u8>, c: u8)
    ensures
        undone(s.push(c), s),
{
    // ? assert(tidied(s.push(c), Tidy::TakeTop) == s);
    assert(s.push(c).drop_last() =~= s);  // ◀ R4
}

// R5 · `match v.pop() { None => …, Some(x) => … }` changes the CONTEXT in each arm. None: v was
// empty. Some(x): x is the old last element and v@ is the old v@.drop_last().
fn r5_take(v: &mut Vec<u8>) -> (r: u8)
    ensures
        old(v)@.len() == 0 ==> r == 0,
        old(v)@.len() > 0 ==> r == old(v)@.last() && final(v)@ == old(v)@.drop_last(),
{
    let mut r: u8 = 0;
    match v.pop() {
        None => {
            // ? assert(old(v)@.len() == 0);
        },
        Some(x) => {
            r = x;  // ◀ R5
        },
    }
    r
}

// R6 · `match t { … }` on an enum value changes the CONTEXT of each arm: t is that variant, with
// its fields bound. A `requires` stated through a match spec fn (fits) is then the arm's own
// fact, so each arm's Vec call meets its precondition.
fn r6_tidy(v: &mut Vec<u8>, t: Tidy)
    requires
        fits(old(v)@, t),  // ◀ R6
    ensures
        final(v)@ == tidied(old(v)@, t),
{
    match t {
        Tidy::TakeTop => {
            let _ = v.pop();
        },
        Tidy::Empty(i) => {
            // ? assert(i < v.len());
            v.set(i, 0);
        },
    }
}

// ==== Part W ==================================================================================

impl Tray {
    spec fn wf(&self) -> bool {
        self.cups@.len() > 0 ==> undone(self.cups@, self.before@)
    }

    // W1 · R1 + R2 + R4: put a cup on, keeping wf. Change the exec state, show with =~= that
    // undoing it gives the old state (old(self) names it), then assign the ghost field.
    fn w1_add(&mut self, c: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cups@ == old(self).cups@.push(c),
            final(self).before@ == old(self).cups@,
    {
        self.cups.push(c);
        proof { assert(self.cups@.drop_last() =~= old(self).cups@); }  // ◀ W1
        self.before = Ghost(old(self).cups@);  // ◀ W1
    }
}

// W2 · R5 + R6: pop the newest job off a list and do it to the tray. The requires says it fits.
fn w2_run_top(v: &mut Vec<u8>, jobs: &mut Vec<Tidy>)
    requires
        old(jobs)@.len() > 0,
        fits(old(v)@, old(jobs)@.last()),
    ensures
        final(v)@ == tidied(old(v)@, old(jobs)@.last()),
        final(jobs)@ == old(jobs)@.drop_last(),
{
    match jobs.pop() {
        None => {
            // ? assert(false);
        },
        Some(t) => {
            // ? assert(t == old(jobs)@.last());
            r6_tidy(v, t);  // ◀ W2
        },
    }
}

} // verus!
