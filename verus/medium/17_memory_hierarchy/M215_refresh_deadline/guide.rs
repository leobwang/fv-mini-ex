/* Guide for M215 (Round-robin refresh meets tREFW).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M215_refresh_deadline/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M215` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a round table of
5 seats and a teapot, not DRAM refresh bins).
Part W: the entries combined, on the same table: the teapot passes BACK one seat (the exercise's
pointer moves forward), so the re-indexing runs the other way.
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, forall, spec fn), structs with pub
fields and impl blocks, &mut self with old/final, Ghost<T> fields read with `@`, Seq indexing.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// at5(s, n): the seat n places clockwise from seat s, at a round table with seats 0..4.
pub open spec fn at5(s: int, n: int) -> int {
    (s + n) % 5
}

// A Table: host is the seat holding the teapot, and the ghost field wait (proof-only) counts, for
// each seat, the rounds it has waited for tea.
pub struct Table {
    pub host: usize,
    pub wait: Ghost<Seq<int>>,
}

impl Table {
    // patient(): host is a seat, wait has one entry per seat, and the seat k places after the
    // host has waited at most k rounds. The forall is used only at a term at5(host, k).
    pub open spec fn patient(&self) -> bool {
        &&& self.host < 5
        &&& self.wait@.len() == 5
        &&& forall|k: int| 0 <= k < 5 ==> self.wait@[#[trigger] at5(self.host as int, k)] <= k
    }
}

// ==== Part R ==================================================================================

// R1 · `Ghost(Seq::new(n, |i: int| e))` in a struct literal changes the CONTEXT: it gives a ghost
// field its first value, built in spec code inside exec code. The verifier then knows the Seq's
// length n and every entry s[i] == e for 0 <= i < n, and nothing about indices outside 0..n-1.
fn r1_open() -> (t: Table)
    ensures
        t.patient(),
        t.host == 0,
{
    let t = Table { host: 0, wait: Ghost(Seq::new(5, |i: int| i)) };
    // ? assert(t.wait@[3] == 3);
    // ? assert(t.wait@[5] == 5);
    // ? let t = Table { host: 0, wait: Ghost(Seq::empty()) };
    t
}

impl Table {
    // R2 · `self.wait = Ghost(self.wait@.update(i, v));` changes the CONTEXT: the ghost field now
    // holds the old Seq with entry i replaced by v. The verifier knows the new entry i, that every
    // other entry kept its old value, and that the length is unchanged. A u64 or usize value goes
    // in as `x as int`. old(self) still names the state at the start of the function.
    fn r2_serve(&mut self, i: usize)
        requires
            old(self).wait@.len() == 5,
            i < 5,
        ensures
            final(self).wait@.len() == 5,
            final(self).wait@[i as int] == 0,
            forall|j: int| 0 <= j < 5 && j != i ==> final(self).wait@[j] == old(self).wait@[j],
    {
        self.wait = Ghost(self.wait@.update(i as int, 0));  // ◀ R2
        // ? assert(self.wait@.len() == old(self).wait@.len());
    }
}

// R3 · `%` by a literal: an equation between `(p + k) % 5` terms, for p, k in known ranges, is
// linear arithmetic, and the verifier proves it when you STATE it (open spec fns such as at5
// unfold). It proves nothing about at5 that nobody asks for. Exec `(p + 4) % 5` on a usize
// cannot overflow once p < 5 is known. Verus's `%` on int is Euclidean: (-1) % 5 == 4.
proof fn r3_mod5(p: int, k: int, b: int)
    requires
        0 <= p < 5,
        0 <= k < 5,
        0 <= b < 5,
{
    // ? assert(at5((p + 4) % 5, k) == at5(p, k - 1));
    // ? assert(at5(p, (b + 6 - p) % 5) == at5(b, 1));
    // ? assert(at5(p, k) == p + k);
}

// R4 · a `forall` in the CONTEXT (from a requires, here patient()) is used only at terms that
// match its trigger: `#[trigger] at5(self.host as int, k)` means "at5(host, something)". The fact
// below is patient() at k = 0, but the goal mentions t.wait@[t.host], not at5(t.host, 0), so
// nothing fires. An assert that mentions the term puts it in place; R3 proves the equation.
proof fn r4_host_waits(t: &Table)
    requires
        t.patient(),
    ensures
        t.wait@[t.host as int] <= 0,
{
    // ? assert(t.wait@[t.host as int] <= 0);
    assert(at5(t.host as int, 0) == t.host);  // ◀ R4
}

// R5 · `assert forall|k: int| R(k) implies Q(k) by { … }` changes the CONTEXT: inside the block
// k is one arbitrary number with R(k) known, and the block proves Q(k); afterwards
// forall k. R(k) ==> Q(k) is known. The block is where a per-k step goes, here the equation
// that turns "k after the previous seat q" into "k - 1 after the host", so patient() fires at k - 1.
// (q is a parameter because a trigger may not contain arithmetic such as (host + 4) % 5.)
proof fn r5_prev_seat(t: &Table, q: int)
    requires
        t.patient(),
        q == (t.host + 4) % 5,
    ensures
        forall|k: int| 1 <= k < 5 ==> t.wait@[#[trigger] at5(q, k)] <= k - 1,
{
    assert forall|k: int| 1 <= k < 5 implies t.wait@[at5(q, k)] <= k - 1 by {
        // ? assert(1 <= k < 5);
        // ? assert(t.wait@[at5(q, k)] <= k - 1);
        assert(at5(q, k) == at5(t.host as int, k - 1));  // ◀ R5
    }
}

// R6 · a WITNESS: to use a forall over places k for a goal about one seat, name the k whose
// trigger term reaches that seat. Here the goal is about the seat after b, at5(b, 1): solve
// at5(host, k) == at5(b, 1) for a k in 0..4, `let k = (b + 6 - host) % 5;` (the + 5 inside keeps it
// non-negative when b + 1 < host), then make the trigger term appear with an assert. A `let` alone
// puts no term in place: Verus replaces k by its definition.
proof fn r6_every_next_seat(t: &Table)
    requires
        t.patient(),
    ensures
        forall|b: int| 0 <= b < 5 ==> t.wait@[#[trigger] at5(b, 1)] <= 4,
{
    assert forall|b: int| 0 <= b < 5 implies t.wait@[at5(b, 1)] <= 4 by {
        let k = (b + 6 - t.host) % 5;
        // ? let k = b + 1 - t.host;
        assert(at5(t.host as int, k) == at5(b, 1));  // ◀ R6
        // ? assert(t.wait@[at5(b, 1)] <= k);
    }
}

// ==== Part W ==================================================================================

impl Table {
    // W1 · R2 + R3 + R5 + R4: the teapot passes back one seat and the new host is served.
    //   order: move host first, because the seat served is the NEW host; then set its wait to 0
    //   (R2); then patient() for the new host, one k at a time (R5): seat k after the new host is
    //   seat k - 1 after the old one (R3), which fires the old patient() (R4). At k == 0 that seat
    //   is the new host itself, just served: the same assert is true there and harmless.
    fn w1_pass_back(&mut self)
        requires
            old(self).patient(),
        ensures
            final(self).patient(),
            final(self).host == (old(self).host + 4) % 5,
    {
        self.host = (self.host + 4) % 5;
        self.wait = Ghost(self.wait@.update(self.host as int, 0));  // ◀ W1
        assert forall|k: int| 0 <= k < 5 implies self.wait@[at5(self.host as int, k)] <= k by {
            assert(at5(self.host as int, k) == at5(old(self).host as int, k - 1));  // ◀ W1
        }
    }
}

} // verus!
