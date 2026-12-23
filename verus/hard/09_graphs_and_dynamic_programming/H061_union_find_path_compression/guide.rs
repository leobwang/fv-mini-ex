/* Guide for H061 (Union-find with path compression).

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
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H061_union_find_path_compression/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H061` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a chain of bosses, not a forest
of classes).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, spec fn, proof fn,
structs with Ghost fields, &mut parameters with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A chain of command on people 0..n-1: boss[x] is x's boss, and x is a chief when boss[x] == x.
// level (ghost) grows strictly from a person to their boss, and top (ghost) bounds every level.
// ok() is the struct's invariant: one forall over x, triggered on self.boss[x].
pub struct Chain {
    pub boss: Vec<usize>,
    pub level: Ghost<Seq<nat>>,
    pub top: Ghost<nat>,
}

impl Chain {
    pub open spec fn ok(&self) -> bool {
        &&& self.level@.len() == self.boss.len()
        &&& forall|x: int| 0 <= x < self.boss.len() ==> {
            &&& (#[trigger] self.boss[x]) < self.boss.len()
            &&& (self.boss[x] != x ==> self.level@[x] < self.level@[self.boss[x] as int])
            &&& self.level@[x] <= self.top@
        }
    }
}

// ==== Part R ==================================================================================

impl Chain {
    // R1 · `assert(self.boss[e] < self.boss.len());` changes the CONTEXT: a forall triggered on
    // self.boss[x] is used only at the x's whose term self.boss[x] appears. Naming the term
    // self.boss[self.boss[x]] makes ok() give its facts about the person boss[x], here that
    // boss[x]'s level is at most top.
    proof fn r1_fire(&self, x: int)
        requires
            self.ok(),
            0 <= x < self.boss.len(),
        ensures
            self.level@[self.boss[x] as int] <= self.top@,
    {
        // ? assert(self.level@[self.boss[x] as int] <= self.top@);
        assert(self.boss[self.boss[x] as int] < self.boss.len());  // ◀ R1
    }
}

// A seating plan: seat[x] is the seat x points at, owner[x] (ghost) the owner of x's seat, and
// age (ghost) grows from x to its owner and to the seat x points at.
pub struct Desk {
    pub seat: Vec<usize>,
    pub owner: Ghost<Seq<int>>,
    pub age: Ghost<Seq<nat>>,
}

impl Desk {
    pub open spec fn ok(&self) -> bool {
        &&& self.owner@.len() == self.seat.len()
        &&& self.age@.len() == self.seat.len()
        &&& forall|x: int| 0 <= x < self.seat.len() ==> {
            &&& (#[trigger] self.seat[x]) < self.seat.len()
            &&& 0 <= self.owner@[x] < self.seat.len()
            &&& (self.owner@[x] != x ==> self.age@[x] < self.age@[self.owner@[x]])
            &&& (self.seat[x] != x ==> self.age@[x] < self.age@[self.seat[x] as int])
        }
    }

    // R2 · `v.set(i, e)` under an invariant triggered on v[y] changes the GOAL: ok() must be
    // re-proved for the new Vec, whose view is the old view with entry i replaced. The old ok()
    // is used only where an old entry is named. Name entry x BEFORE the write (afterwards nothing
    // names its old value), and after the write name every entry with an `assert forall … by {}`
    // whose trigger is self.seat[y]: each unchanged entry then meets the old ok(). Without the
    // two steps the solver sometimes finds these instances by itself and sometimes not, depending
    // on the rest of the file; `#[verifier::spinoff_prover]` checks this fn in a fresh solver, so
    // the experiment shows what happens when nothing helps.
    #[verifier::spinoff_prover]
    fn r2_move(&mut self, x: usize, t: usize)
        requires
            old(self).ok(),
            x < old(self).seat.len(),
            t < old(self).seat.len(),
            old(self).owner@[x as int] == t,
            old(self).seat[t as int] == t,
        ensures
            final(self).ok(),
            final(self).seat@ == old(self).seat@.update(x as int, t),
    {
        assert(self.seat[x as int] < self.seat.len());  // ◀ R2
        self.seat.set(x, t);
        // ? assert(self.seat[x as int] == t);
        assert forall|y: int| 0 <= y < self.seat.len() implies (#[trigger] self.seat[y]) < self.seat.len() by {}  // ◀ R2
    }
}

impl Chain {
    // R3 · `decreases e` on a recursive fn changes the GOAL LIST: every recursive call must make e
    // smaller and keep it >= 0. e may read Ghost fields: top - level[x] shrinks as x climbs,
    // because level grows toward the chief and never passes top. Both facts come from ok() at x
    // and at boss[x]; R1's lemma names the second.
    fn r3_chief(&self, x: usize) -> (h: usize)
        requires
            self.ok(),
            x < self.boss.len(),
        ensures
            h < self.boss.len(),
            self.boss[h as int] == h,
        decreases self.top@ - self.level@[x as int],
    {
        let b = self.boss[x];
        if b == x {
            return x;
        }
        proof {
            self.r1_fire(x as int);  // ◀ R3
        }
        self.r3_chief(b)
    }

    // R4 · `self.f = Ghost(e);` changes the CONTEXT: afterwards self.f@ == e, and the invariant
    // must hold for the new value. Raising a chief's level can pass top, so top is raised too.
    fn r4_raise(&mut self, h: usize)
        requires
            old(self).ok(),
            h < old(self).boss.len(),
            old(self).boss[h as int] == h,
        ensures
            final(self).ok(),
            final(self).boss.len() == old(self).boss.len(),
            final(self).boss[h as int] == h,  // ◀ R6
            final(self).level@[h as int] == old(self).level@[h as int] + 1,
    {
        let ghost v: nat = self.level@[h as int] + 1;
        self.level = Ghost(self.level@.update(h as int, v));  // ◀ R4
        // ? assert(self.ok());
        self.top = Ghost(if v > self.top@ { v } else { self.top@ });  // ◀ R4
    }
}

impl Desk {
    // R5 · `Ghost(Seq::new(len, |y: int| f(y)))` changes the CONTEXT: a new ghost sequence of
    // length len whose entry y is f(y). Here every x owned by a is handed over to z; snapshot the
    // old sequence first (`let ghost s = …`), since f reads it.
    fn r5_hand_over(&mut self, a: usize, z: usize)
        ensures
            final(self).seat@ == old(self).seat@,
            final(self).owner@.len() == old(self).owner@.len(),
            forall|y: int| 0 <= y < old(self).owner@.len() ==> #[trigger] final(self).owner@[y]
                == if old(self).owner@[y] == a { z as int } else { old(self).owner@[y] },
    {
        let ghost s = self.owner@;
        self.owner = Ghost(Seq::new(s.len(), |y: int| if s[y] == a { z as int } else { s[y] }));  // ◀ R5
        // ? self.owner = Ghost(Seq::new(s.len(), |y: int| z as int));
    }
}

impl Chain {
    // R6 · a call `self.m(…)` on a `&mut self` method changes the CONTEXT: afterwards the caller
    // knows about self only m's ensures (final(self) there). Anything the next line needs must
    // be in them: here the second call needs boss[h] == h again, which only r4_raise's ensures
    // can provide (the step is that clause, in r4_raise above).
    fn r6_raise_twice(&mut self, h: usize)
        requires
            old(self).ok(),
            h < old(self).boss.len(),
            old(self).boss[h as int] == h,
        ensures
            final(self).ok(),
            final(self).level@[h as int] == old(self).level@[h as int] + 2,
    {
        self.r4_raise(h);
        // ? assert(self.level@.len() == self.boss.len());
        self.r4_raise(h);
    }
}

// ==== Part W ==================================================================================

impl Chain {
    // W1 · R3 + R1 + R6: point x straight at its chief h, recursively, and return h.
    //   decreases is measured on old(self) (R3), and R1's lemma shows it shrinks. After the
    //   recursive call only its ensures are known (R6): it must say that level is unchanged, or
    //   ok() after the write cannot compare levels. In this file the write boss[x] = h needs no
    //   R2 step; an invariant shaped like Desk's (a ghost sequence indexed by a ghost value) does.
    fn w1_flatten(&mut self, x: usize) -> (h: usize)
        requires
            old(self).ok(),
            x < old(self).boss.len(),
        ensures
            final(self).ok(),
            final(self).boss.len() == old(self).boss.len(),
            final(self).level@ == old(self).level@,  // ◀ W1
            final(self).boss[h as int] == h,
            final(self).boss[x as int] == h,
        decreases old(self).top@ - old(self).level@[x as int],
    {
        let b = self.boss[x];
        if b == x {
            return x;
        }
        proof {
            self.r1_fire(x as int);  // ◀ W1
        }
        let h = self.w1_flatten(b);
        self.boss.set(x, h);
        h
    }
}

} // verus!
