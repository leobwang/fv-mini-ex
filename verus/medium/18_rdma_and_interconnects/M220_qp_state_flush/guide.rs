/* Guide for M220 (QP states and flush on error).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M220_qp_state_flush/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M220` runs every experiment and prints what it says.
  - To try a step of the exercise on its own, copy solution.rs or your problem.rs somewhere, edit
    the copy, and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lamp with three levels and a
cloakroom that keeps coat tags; no queues, no work requests, no completions).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
&mut parameters with old/final, spec fn, enums with `is`), and M037's "every entry pushed so far
is right" loop invariant.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lamp has three levels. `Copy` lets exec code copy a Lamp out of a field (a match on a pair
// of them needs that).
#[derive(Clone, Copy)]
enum Lamp {
    Off,
    Dim,
    Bright,
}

// may_turn(a, b): the lamp may go from level a to level b. Any level may switch Off; otherwise
// it goes up one level at a time.
spec fn may_turn(a: Lamp, b: Lamp) -> bool {
    match (a, b) {
        (_, Lamp::Off) => true,
        (Lamp::Off, Lamp::Dim) => true,
        (Lamp::Dim, Lamp::Bright) => true,
        _ => false,
    }
}

// A cloakroom: its lamp, and the tags of the coats hanging there, in the order they came.
// tidy(): coats hang only while the lamp is Bright.
struct Room {
    lamp: Lamp,
    coats: Vec<u32>,
}

impl Room {
    spec fn tidy(&self) -> bool {
        self.coats.len() > 0 ==> self.lamp is Bright
    }
}

// A receipt for one coat tag.
enum Kind {
    Kept,
    Returned,
}

struct Receipt {
    tag: u32,
    kind: Kind,
}

// returned(s): one Returned receipt per tag of s, in the same order.
spec fn returned(s: Seq<u32>) -> Seq<Receipt> {
    s.map_values(|t: u32| Receipt { tag: t, kind: Kind::Returned })
}

// ==== Part R ==================================================================================

// R1 · an exec `match (a, b)` on a pair of enum values changes the GOAL LIST: with
// `ensures ok == may_turn(a, b)`, each arm proves its result for the pairs it catches (the pairs
// no earlier arm caught). A missing arm sends its pairs to `_ => false`. The arms work like the
// spec fn's: in order, first match wins.
fn r1_turn(a: Lamp, b: Lamp) -> (ok: bool)
    ensures
        ok == may_turn(a, b),
{
    match (a, b) {
        // ? (Lamp::Dim, _) => false,
        (_, Lamp::Off) => true,
        (Lamp::Off, Lamp::Dim) => true,
        (Lamp::Dim, Lamp::Bright) => true,  // ◀ R1
        _ => false,
    }
}

// R2 · `ensures !done ==> *final(self) == *old(self)` changes the GOAL LIST: on every path that
// returns false the whole struct, every field, must be what it was at the start. Decide first,
// and return before the first assignment. (`final(self)` and `old(self)` are references here:
// whole-struct equality needs the `*`.)
impl Room {
    fn r2_try_turn(&mut self, to: Lamp) -> (done: bool)
        ensures
            done == may_turn(old(self).lamp, to),
            done ==> final(self).lamp == to,
            !done ==> *final(self) == *old(self),
    {
        let ok = r1_turn(self.lamp, to);
        // ? self.lamp = to;
        if !ok { return false; }  // ◀ R2
        self.lamp = to;
        true
    }
}

// R3 · assigning a field, `self.coats = Vec::new();`, changes the CONTEXT: afterwards
// self.coats@ is empty and every other field keeps its value. Exec code cannot test a variant
// with `is` ("cannot test variant in exec mode"): use `matches!(x, Lamp::Off)`, `if let` or a
// match.
impl Room {
    fn r3_set(&mut self, to: Lamp)
        ensures
            final(self).lamp == to,
            final(self).coats@ == if to is Off { Seq::<u32>::empty() } else { old(self).coats@ },
    {
        if matches!(to, Lamp::Off) {
            self.coats = Vec::new();  // ◀ R3
        }
        // ? assert(self.coats@ == old(self).coats@);
        self.lamp = to;
        // ? assert(to is Off || self.coats@ == old(self).coats@);
    }
}

// R4 · `requires old(self).tidy()` adds a struct's well-formedness to the CONTEXT, and
// `ensures final(self).tidy()` adds it to the GOAL LIST. A change that does not touch coats keeps
// tidy only because of what tidy said before: a lamp that is not Bright has no coats.
impl Room {
    fn r4_dim(&mut self)
        requires
            old(self).tidy(),  // ◀ R4
            old(self).lamp is Off,
        ensures
            final(self).tidy(),
    {
        self.lamp = Lamp::Dim;
    }
}

// R5 · `s.map_values(|t: u32| Receipt { .. })` puts into the CONTEXT, for each use, that the
// result has s's length and that entry k is the struct built from s[k]. A struct literal
// directly after `==` must be in parentheses: `r == (Receipt { .. })`.
proof fn r5_map(s: Seq<u32>)
    requires
        s.len() == 2,
{
    // ? assert(returned(s).len() == 2);
    // ? assert(returned(s)[1] == (Receipt { tag: s[1], kind: Kind::Returned }));
    // ? assert(returned(s)[1] == (Receipt { tag: s[1], kind: Kind::Kept }));
}

// R6 · a loop that builds a Vec equal to a map_values keeps "the part built so far is the map of
// the part read so far": `r@ == returned(s@.subrange(0, i as int))`. One push extends both sides
// by one entry, so the verifier keeps it, and at i = s.len() it is the whole map.
fn r6_hand_back(s: &Vec<u32>) -> (r: Vec<Receipt>)
    ensures
        r@ == returned(s@),
{
    let mut r: Vec<Receipt> = Vec::new();
    for i in 0..s.len()
        invariant
            r@ == returned(s@.subrange(0, i as int)),  // ◀ R6
    {
        r.push(Receipt { tag: s[i], kind: Kind::Returned });
    }
    r
}

// R7 · a loop that assigns nothing in self leaves self in the CONTEXT as it was before the loop:
// no invariant about self is needed. Here the lamp is changed before the loop; the loop only
// reads self.coats.
impl Room {
    fn r7_count(&mut self) -> (n: usize)
        ensures
            n == old(self).coats.len(),
            final(self).lamp is Off,
    {
        self.lamp = Lamp::Off;
        let mut n: usize = 0;
        for i in 0..self.coats.len()
            invariant
                n == i,
        {
            // ? assert(self.coats.len() == old(self).coats.len() && self.coats@ == old(self).coats@);
            // ? assert(*self == *old(self));
            n = n + 1;
        }
        n
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: hang a coat. Only a Bright room takes coats; otherwise nothing changes.
// tidy is kept because the room is Bright whenever a tag is pushed.
impl Room {
    fn w1_hang(&mut self, tag: u32) -> (done: bool)
        requires
            old(self).tidy(),
        ensures
            final(self).tidy(),
            done == old(self).lamp is Bright,
            done ==> final(self).coats@ == old(self).coats@.push(tag),
            !done ==> *final(self) == *old(self),
    {
        if !matches!(self.lamp, Lamp::Bright) {
            return false;  // ◀ W1
        }
        self.coats.push(tag);
        true
    }
}

// W2 · R3 + R6 + R7: close the cloakroom. Hand back one Returned receipt per coat, in the order
// they came, then empty the room and switch the lamp Off.
impl Room {
    fn w2_close(&mut self) -> (r: Vec<Receipt>)
        ensures
            r@ == returned(old(self).coats@),
            final(self).coats.len() == 0,
            final(self).lamp is Off,
    {
        let mut r: Vec<Receipt> = Vec::new();
        for i in 0..self.coats.len()
            invariant
                r@ == returned(self.coats@.subrange(0, i as int)),  // ◀ W2
        {
            r.push(Receipt { tag: self.coats[i], kind: Kind::Returned });
        }
        self.coats = Vec::new();  // ◀ W2
        self.lamp = Lamp::Off;
        r
    }
}

} // verus!
