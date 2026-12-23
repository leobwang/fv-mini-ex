/* Guide for H037 (Order-statistic tree: select and rank).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H037_order_statistic_tree/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H037` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>` (it prints the whole output; plain `./check` prints the last 25
    lines and only the message and location of each earlier error).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a hanging Mobile of weights,
not a search tree of keys).
Assumed: Verus basics (fn, requires/ensures, enums and match, Box, spec fn, proof fn, lemma
calls, recursive spec fns with decreases, `decreases self` on a recursive exec fn), consuming a
Box enum by value and rebuilding it (H036), and Seq: s.len(), s[i], `+`, seq![x].
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Mobile hangs weights from bars. A Hook holds nothing; a Bar holds `weight` and hangs a
// Mobile on each side. weights() reads the weights left to right; mass() is their sum. Every
// Bar also caches `total`, and tallied() says each cached total equals its Mobile's mass().
// light(cap) says every weight is below cap.
enum Mobile {
    Hook,
    Bar { left: Box<Mobile>, weight: u32, total: u32, right: Box<Mobile> },
}

impl Mobile {
    spec fn weights(self) -> Seq<u32>
        decreases self,
    {
        match self {
            Mobile::Hook => seq![],
            Mobile::Bar { left, weight, right, .. } => left.weights() + seq![weight] + right.weights(),
        }
    }

    spec fn mass(self) -> nat
        decreases self,
    {
        match self {
            Mobile::Hook => 0,
            Mobile::Bar { left, weight, right, .. } => left.mass() + weight as nat + right.mass(),
        }
    }

    spec fn tallied(self) -> bool
        decreases self,
    {
        match self {
            Mobile::Hook => true,
            Mobile::Bar { left, total, right, .. } => left.tallied() && right.tallied() && total == self.mass(),
        }
    }

    spec fn light(self, cap: u32) -> bool
        decreases self,
    {
        match self {
            Mobile::Hook => true,
            Mobile::Bar { left, weight, right, .. } => weight < cap && left.light(cap) && right.light(cap),
        }
    }
}

// ==== Part R ==================================================================================

impl Mobile {
    // R1 · a cached field is only a number until a recursive predicate fixes its meaning. The
    // `requires self.tallied()` puts into the CONTEXT that the root's `total` equals mass(), and
    // (one unfolding further) that both sides are tallied too, so a recursive call on a side
    // may assume it. Reading the field, `*total` (self is a reference), is then the answer.
    fn r1_total(&self) -> (t: u32)
        requires
            self.tallied(),  // ◀ R1
        ensures
            t == self.mass(),
    {
        match self {
            Mobile::Hook => 0,
            Mobile::Bar { left, total, .. } => {
                // ? assert(left.tallied());
                *total
            },
        }
    }

    // R2 · `a + seq![x] + b` is indexed by the verifier by itself (it changes nothing; the probes
    // show what is known): position a.len() is x, and position a.len() + 1 + j is b[j]. So a
    // position of the whole tells which part holds it. `unreached()` adds the GOAL "this arm
    // cannot happen"; the requires is what rules the Hook arm out.
    fn r2_middle(&self) -> (w: u32)
        requires
            self is Bar,  // ◀ R2
        ensures
            w == self.weights()[self->left.weights().len() as int],
    {
        match self {
            Mobile::Hook => unreached(),
            Mobile::Bar { left, weight, right, .. } => {
                // ? assert(self.weights().len() == left.weights().len() + 1 + right.weights().len());
                // ? assert(forall|j: int| 0 <= j < right.weights().len() ==> self.weights()[left.weights().len() + 1 + j] == #[trigger] right.weights()[j]);
                // ? assert(self.weights()[0] == *weight);
                *weight
            },
        }
    }
}

// R3 · a fact about EVERY position needs an induction on the Mobile: a proof fn with
// `decreases m` that, at a Bar, splits the position j against n = left.weights().len() (R2)
// and calls itself on the side that holds j, at that side's position. Each call puts its
// ensures for that side into the CONTEXT. Position n is the Bar's own weight: no call.
proof fn r3_light_at(m: Mobile, cap: u32, j: int)
    requires
        m.light(cap),
        0 <= j < m.weights().len(),
    ensures
        m.weights()[j] < cap,
    decreases m,
{
    match m {
        Mobile::Hook => {},
        Mobile::Bar { left, right, .. } => {
            let n = left.weights().len() as int;
            // ? r3_light_at(m, cap, j);
            if j < n {
                r3_light_at(*left, cap, j);  // ◀ R3
            } else if j > n {
                r3_light_at(*right, cap, j - n - 1);  // ◀ R3
            }
        },
    }
}

// R4 · `assert forall|j: int| R(j) implies Q(j) by { … }` changes the CONTEXT: the block proves
// Q(j) for an arbitrary j with R(j) known, here by calling the one-position lemma R3 at j, and
// afterwards the forall is known. A lemma about one position cannot be called for all of them
// any other way.
proof fn r4_all_light(m: Mobile, cap: u32)
    requires
        m.light(cap),
    ensures
        forall|j: int| 0 <= j < m.weights().len() ==> #[trigger] m.weights()[j] < cap,
{
    // ? assert(m.weights().len() > 0 ==> m.weights()[0] < cap);
    assert forall|j: int| 0 <= j < m.weights().len() implies m.weights()[j] < cap by {
        r3_light_at(m, cap, j);  // ◀ R4
    }
}

impl Mobile {
    // R5 · after a recursive call, the CONTEXT holds only the callee's ensures about the result.
    // Rebuilding a Bar recomputes its cached total from the new side's total, a u32 sum; it fits
    // only if the ensures says how much the side grew. A contract too weak for its own recursion
    // is strengthened with one more ensures clause.
    fn r5_hang(self, w: u32) -> (r: Mobile)
        requires
            self.tallied(),
            self.mass() + w <= u32::MAX,
        ensures
            r.tallied(),
            r.mass() == self.mass() + w,  // ◀ R5
        decreases self,
    {
        match self {
            Mobile::Hook => Mobile::Bar { left: Box::new(Mobile::Hook), weight: w, total: w, right: Box::new(Mobile::Hook) },
            Mobile::Bar { left, weight, total, right } => {
                let nl = (*left).r5_hang(w);
                // ? assert(nl.tallied());
                let t = nl.r1_total() + weight + right.r1_total();
                Mobile::Bar { left: Box::new(nl), weight, total: t, right }
            },
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: if the left side of a Bar is light, so is every position of the whole
// Mobile that lies in its left part (positions below n keep their index there, R2). An assert
// forall over that range, with R3's lemma on the left side inside.
proof fn w1_left_part(m: Mobile, cap: u32)
    requires
        m is Bar,
        m->left.light(cap),
    ensures
        forall|j: int| 0 <= j < m->left.weights().len() ==> #[trigger] m.weights()[j] < cap,
{
    assert forall|j: int| 0 <= j < m->left.weights().len() implies m.weights()[j] < cap by {
        r3_light_at(*m->left, cap, j);  // ◀ W1
    }
}

} // verus!
