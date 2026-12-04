/* Guide for M062 (Default method verified once).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M062_trait_default_method/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M062` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Sink, no BoundedLog).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn), and M061: a trait with spec fns and method contracts, impl Trait for S, a generic
client, old/final of &mut self.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Tank: things with an abstract fill level and a limit (spec fns with no body in the
// trait), read in exec code by level_exec / limit_exec, and filled one unit at a time by
// fill_one while below the limit. The other methods are DEFAULT methods: their bodies are written
// once, in the trait, and every impl inherits them. Cup (below the trait) implements Tank with
// level = ml and limit = max, and writes only level_exec, limit_exec and fill_one.
trait Tank {
    spec fn level(&self) -> nat;

    spec fn limit(&self) -> nat;

    fn level_exec(&self) -> (n: u32)
        ensures
            n == self.level(),
    ;

    fn limit_exec(&self) -> (n: u32)
        ensures
            n == self.limit(),
    ;

    fn fill_one(&mut self)
        requires
            self.level() < self.limit(),
        ensures
            final(self).level() == old(self).level() + 1,
            final(self).limit() == old(self).limit(),
    ;

    // ==== Part R ==============================================================================

    // R1 · a DEFAULT method (a trait method with a body) changes the GOAL LIST once for all impls:
    // its body is verified here, a single time, for an unknown Self. level() and limit() have no
    // body in it, so the CONTEXT holds only its own requires and the ensures of the calls it
    // makes. Every impl then inherits the method with its contract, with nothing left to prove.
    // A fact that holds for every Cup (limit() == max fits in a u32) is unknown here: the body
    // must work for any Self.
    fn fill_two(&mut self)
        requires
            self.level() + 2 <= self.limit(),
        ensures
            final(self).level() == old(self).level() + 2,
            final(self).limit() == old(self).limit(),
    {
        // ? assert(self.limit() >= 2);
        // ? assert(self.limit() <= 0xffff_ffff);
        self.fill_one();
        // ? assert(self.level() == old(self).level() + 1);
        self.fill_one();  // ◀ R1
    }

    // R2 · a `while` guard that calls exec methods changes the CONTEXT. Each call's ensures turns
    // the exec test into a spec fact: in the body the guard gives level() < limit(), which is
    // fill_one's requires; after the loop the negated guard is known, "k == n or no room"
    // (level() >= limit(); "exactly full" needs a bound in the invariant, R5).
    fn fill_while_room(&mut self, n: u32) {
        let mut k: u32 = 0;
        while k < n
            && self.level_exec() < self.limit_exec()  // ◀ R2
            invariant
                k <= n,
            decreases n - k,
        {
            self.fill_one();
            k = k + 1;
        }
        // ? assert(k == n || self.level() >= self.limit());
        // ? assert(k == n || self.level() == self.limit());
    }

    // R3 · a loop that changes self through `&mut self` changes the CONTEXT: inside and after the
    // loop, only the invariant describes self. Even a value that no call changes (limit(), kept by
    // fill_one's ensures) is forgotten unless the invariant ties it to old(self), the value at
    // entry. The requires is restated in terms of old(self), which the loop does not change.
    fn fill_n(&mut self, n: u32)
        requires
            self.level() + n <= self.limit(),
        ensures
            final(self).level() == old(self).level() + n,
    {
        let mut k: u32 = 0;
        while k < n
            invariant
                k <= n,
                old(self).level() + n <= old(self).limit(),
                self.limit() == old(self).limit(),  // ◀ R3
                self.level() == old(self).level() + k,
            decreases n - k,
        {
            self.fill_one();
            k = k + 1;
        }
    }

    // R5 · a BOUND in the invariant changes the CONTEXT after the loop: the negated guard says
    // only level() >= limit(); with level() <= limit() kept by the loop, that is level() ==
    // limit(). (R4 is the free fn r4_append_prefix below the trait.)
    fn fill_to_limit(&mut self)
        requires
            self.level() <= self.limit(),
        ensures
            final(self).level() == final(self).limit(),
    {
        while self.level_exec() < self.limit_exec()
            invariant
                self.level() <= self.limit(),  // ◀ R5
            decreases self.limit() - self.level(),
        {
            self.fill_one();
        }
    }

    // ==== Part W ==============================================================================

    // W1 · R1 + R2 + R3 + R5: a default method that fills toward a target t and stops at t or at
    // the limit, whichever comes first.
    //   guard: below t, and room left, asked through level_exec / limit_exec (R2);
    //   invariant: the limit is the one at entry (R3), the bound level() <= limit() (R5), and
    //   level() <= t; after the loop the negated guard plus the bounds give the last ensures.
    fn fill_toward(&mut self, t: u32)
        requires
            self.level() <= self.limit(),
            self.level() <= t,
        ensures
            final(self).limit() == old(self).limit(),
            final(self).level() <= final(self).limit(),
            final(self).level() <= t,
            final(self).level() == t || final(self).level() == final(self).limit(),
    {
        while self.level_exec() < t
            && self.level_exec() < self.limit_exec()  // ◀ W1
            invariant
                self.limit() == old(self).limit(),  // ◀ W1
                self.level() <= self.limit(),  // ◀ W1
                self.level() <= t,
            decreases t - self.level(),
        {
            self.fill_one();
        }
    }
}

// R4 · `invariant w@ == old(w)@ + xs@.subrange(0, k as int)` changes the GOAL LIST: "what was
// there at entry, followed by the first k elements of xs". One pass pushes xs[k], and the
// verifier sees by itself that this is the same invariant at k + 1 (no `=~=` needed). At the exit
// k == m, so the invariant is the ensures.
fn r4_append_prefix(w: &mut Vec<u8>, xs: &Vec<u8>, m: usize)
    requires
        m <= xs.len(),
    ensures
        final(w)@ == old(w)@ + xs@.subrange(0, m as int),
{
    let mut k: usize = 0;
    while k < m
        invariant
            k <= m,
            m <= xs.len(),
            w@ == old(w)@ + xs@.subrange(0, k as int),  // ◀ R4
        decreases m - k,
    {
        w.push(xs[k]);
        // ? assert(w@ == old(w)@ + xs@.subrange(0, k + 1));
        k = k + 1;
    }
}

// Cup implements Tank: three bodies, and fill_two, fill_while_room, fill_n, fill_to_limit and
// fill_toward are inherited, already verified.
struct Cup {
    ml: u32,
    max: u32,
}

impl Tank for Cup {
    spec fn level(&self) -> nat {
        self.ml as nat
    }

    spec fn limit(&self) -> nat {
        self.max as nat
    }

    fn level_exec(&self) -> (n: u32) {
        self.ml
    }

    fn limit_exec(&self) -> (n: u32) {
        self.max
    }

    fn fill_one(&mut self) {
        self.ml = self.ml + 1;
    }
}

// R6 · calling an INHERITED default method on a concrete type changes the CONTEXT: c.fill_two()
// has the trait's contract, and since Cup's spec fn bodies are known here, level() and limit()
// unfold to the fields. Cup never wrote fill_two, and nothing about it is re-verified for Cup.
fn r6_two_more(c: &mut Cup)
    requires
        c.ml == 3,
        c.max == 10,
    ensures
        final(c).ml == 5,
{
    // ? assert(c.level() == 3);
    // ? assert(c.limit() <= 0xffff_ffff);
    c.fill_two();  // ◀ R6
}

// W2 · R6 with a disjunction: fill a Cup at 3 of 5 toward 10. fill_toward's last ensures says
// "reached 10, or full"; with level() <= limit() == 5, only "full" is possible, so ml == 5.
fn w2_fill_small(c: &mut Cup)
    requires
        c.ml == 3,
        c.max == 5,
    ensures
        final(c).ml == 5,
{
    c.fill_toward(10);  // ◀ W2
    // ? assert(c.ml == 10 || c.ml == c.max);
}

} // verus!
