/* Guide for H081 (Collapse 512 pages into 2 MiB).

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
  - To try a SKELETON checkpoint, copy problem.rs (or your solution) to a scratch file outside
    the problem folder, delete the step there and run `tools/check-file <copy>`: it verifies the
    copy with the learner settings and leaves problem.rs alone.
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H081_collapse_huge_page/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H081` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a toy two-level table).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Vec and v@, spec fn,
proof fn, assert forall), `&mut` with old/final, `assert(F) by (bit_vector);` (E029), and the
topic's earlier guides: M145 (index bridge, exact read, early return), M148 (bit_vector with
`requires`, struct-valued spec fns) and M150 (a zeroing loop and its two invariants).
*/
use vstd::prelude::*;
use vstd::imap::IMap;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy two-level table (M145's guide). Physical memory is a flat Seq<u64>; table f holds the 16
// words f*16 .. f*16+15, and slot(mem, f, i) is its entry i. An entry e is valid when bit 0 is
// set, writable when bit 1 is set, and names the frame in bits 8..23: frame16(e).
pub open spec fn valid(e: u64) -> bool {
    e & 1u64 != 0
}

pub open spec fn writable(e: u64) -> bool {
    e & 2u64 != 0
}

pub open spec fn frame16(e: u64) -> nat {
    ((e & 0xff_ff00u64) >> 8u64) as nat
}

pub open spec fn slot(mem: Seq<u64>, f: nat, i: nat) -> u64 {
    mem[(f * 16 + i) as int]
}

// The lookup of a 16-bit address a: top index a / 4096 % 16, leaf index a / 256 % 16, offset
// a % 256. The writable bit of the result is the AND over both levels.
pub open spec fn look(mem: Seq<u64>, root: nat, a: nat) -> Option<(nat, bool)> {
    let t = slot(mem, root, (a / 4096) % 16);
    if !valid(t) {
        None
    } else {
        let l = slot(mem, frame16(t), (a / 256) % 16);
        if !valid(l) {
            None
        } else {
            Some((frame16(l) * 256 + a % 256, writable(t) && writable(l)))
        }
    }
}

// up(mem, tops, f, i): entry i of the top table f (one of the set tops) is valid, so it names a
// leaf table. A named predicate: a forall triggered by up(..) fires only where up(..) is written.
pub open spec fn up(mem: Seq<u64>, tops: Set<nat>, f: nat, i: nat) -> bool {
    tops.contains(f) && i < 16 && valid(slot(mem, f, i))
}

// single(mem, tops): no two valid top entries name the same leaf table.
pub open spec fn single(mem: Seq<u64>, tops: Set<nat>) -> bool {
    forall|f: nat, i: nat, g: nat, j: nat|
        #[trigger] up(mem, tops, f, i) && #[trigger] up(mem, tops, g, j)
            && frame16(slot(mem, f, i)) == frame16(slot(mem, g, j)) ==> f == g && i == j
}

// ==== Part R ==================================================================================

// R1 · `assert(e & M == e0 & M <==> (bits of e == bits of e0)) by (bit_vector);` changes the
// CONTEXT. One exec comparison of two masked words then decides several flag equalities at once:
// with the fact known, `e & 3 != e0 & 3` tells the verifier that valid or writable differ, and
// `==` that both agree. The ordinary solver does not see that by itself (`&` means nothing to it).
fn r1_same_flags(e: u64, e0: u64) -> (r: bool)
    ensures
        r == (valid(e) == valid(e0) && writable(e) == writable(e0)),
{
    assert(e & 3u64 == e0 & 3u64 <==> (valid(e) == valid(e0) && writable(e) == writable(e0))) by (bit_vector);  // ◀ R1
    e & 3 == e0 & 3
}

// R2 · a check loop that returns false at the first bad entry changes the GOAL LIST: the
// invariant "every entry checked so far is good" gives `true` after the loop, and each
// `return false` must show one bad entry. That entry is slot(mem@, f, i), the trigger of the
// ensures' forall; the exec read mem[k] is a word, not that term. `assert(e == slot(mem@, f, i));`
// writes the term, so the verifier finds the counterexample.
fn r2_all_valid(mem: &Vec<u64>, f: u64) -> (ok: bool)
    requires
        (f + 1) * 16 <= mem.len(),
    ensures
        ok == forall|i: nat| i < 16 ==> valid(#[trigger] slot(mem@, f as nat, i)),
{
    for i in 0..16u64
        invariant
            (f + 1) * 16 <= mem.len(),
            forall|k: nat| k < i ==> valid(#[trigger] slot(mem@, f as nat, k)),  // ◀ R2
    {
        let e = mem[(f * 16 + i) as usize];
        assert(e == slot(mem@, f as nat, i as nat));  // ◀ R2
        if e & 1 == 0 {
            return false;
        }
    }
    true
}

// R3 · `assert(up(mem, tops, f, i));` changes the CONTEXT: it writes the term up(mem, tops, f, i),
// and a forall whose trigger is up(..), such as single, fires on it. Facts that say the same
// thing in other words (tops.contains(f), valid(slot(..))) do not fire it, since the trigger
// is a function call that has to appear. Here two up(..) terms are needed: one comes from the
// requires, the step writes the other.
proof fn r3_mention(mem: Seq<u64>, tops: Set<nat>, f: nat, i: nat, g: nat, j: nat)
    requires
        single(mem, tops),
        up(mem, tops, g, j),
        tops.contains(f),
        i < 16,
        valid(slot(mem, f, i)),
        !(f == g && i == j),
    ensures
        frame16(slot(mem, f, i)) != frame16(slot(mem, g, j)),
{
    assert(up(mem, tops, f, i));  // ◀ R3
}

// R4 · `assert forall|x| P(x) implies Q(#[trigger] t(x)) by {}` with a NEW trigger changes the
// CONTEXT. A goal such as "every valid entry of m2 names a table in tabs" is a forall triggered
// by slot(m2, f, i); a fact triggered by up(m2, ..) never meets it, even with the same
// meaning. Restating the fact with the trigger the goal needs (an empty `by`) lets it fire.
proof fn r4_retrigger(m: Seq<u64>, m2: Seq<u64>, tops: Set<nat>, tabs: Set<nat>)
    requires
        forall|f: nat, i: nat| tops.contains(f) && i < 16 && valid(#[trigger] slot(m, f, i)) ==> tabs.contains(frame16(slot(m, f, i))),
        forall|f: nat, i: nat| #[trigger] up(m2, tops, f, i) ==> slot(m2, f, i) == slot(m, f, i),
    ensures
        forall|f: nat, i: nat| tops.contains(f) && i < 16 && valid(#[trigger] slot(m2, f, i)) ==> tabs.contains(frame16(slot(m2, f, i))),
{
    assert forall|f: nat, i: nat| up(m2, tops, f, i) implies #[trigger] slot(m2, f, i) == slot(m, f, i) by {}  // ◀ R4
}

// R5 · a WITNESS term: to use a fact about every entry k of table t at the one entry that maps
// frame g, write that entry, slot(m, t, (g - b) as nat). The verifier never invents the index
// g - b itself; the assert gives the forall its instance, and the rest is arithmetic.
proof fn r5_witness(m: Seq<u64>, t: nat, b: nat, s: Set<nat>, g: nat)
    requires
        forall|k: nat| k < 16 ==> frame16(#[trigger] slot(m, t, k)) == b + k && !s.contains(frame16(slot(m, t, k))),
        b <= g < b + 16,
    ensures
        !s.contains(g),
{
    // ? assert(!s.contains(g));
    assert(frame16(slot(m, t, (g - b) as nat)) == g);  // ◀ R5
}

// R6 · a frame fact stated at the level of the terms the goals use, asserted ONCE, changes the
// CONTEXT. Here m2 equals m outside block z, as a fact about words m2[k]; the goal is about
// entries slot(m2, fs[k], j) of other tables. To connect the two inside the quantified goal the
// verifier must unfold slot and see that table fs[k] lies outside block z, and it does not.
// same16 says it per entry; `assert(same16(..));` proves it on its own, and then it fires on
// every slot(m2, ..) of the goal.
spec fn same16(m: Seq<u64>, m2: Seq<u64>, z: nat) -> bool {
    &&& m2.len() == m.len()
    &&& forall|f: nat, i: nat| (f + 1) * 16 <= m.len() && f != z && i < 16 ==> #[trigger] slot(m2, f, i) == slot(m, f, i)
}

proof fn r6_once(m: Seq<u64>, m2: Seq<u64>, z: nat, fs: Seq<nat>)
    requires
        m2.len() == m.len(),
        forall|k: int| 0 <= k < m.len() && !(z * 16 <= k < z * 16 + 16) ==> #[trigger] m2[k] == m[k],
        forall|k: int| 0 <= k < fs.len() ==> fs[k] != z && (fs[k] + 1) * 16 <= m.len(),
        forall|k: int, j: nat| 0 <= k < fs.len() && j < 16 ==> #[trigger] slot(m, fs[k], j) == 0,
    ensures
        forall|k: int, j: nat| 0 <= k < fs.len() && j < 16 ==> #[trigger] slot(m2, fs[k], j) == 0,
{
    assert(same16(m, m2, z));  // ◀ R6
}

// A pool of counters (the allocator guides' object): low counts up, free is a ghost set of the
// values handed back, and tags is a ghost map from some values to a tag. ok(): every value in
// free is below low.
struct Pool {
    low: u64,
    free: Ghost<Set<nat>>,
    tags: Ghost<Map<nat, nat>>,
}

impl Pool {
    spec fn ok(&self) -> bool {
        forall|x: nat| #[trigger] self.free@.contains(x) ==> x < self.low
    }

    // R7 · `proof { self.free@ = self.free@.insert(x as nat); }` changes the CONTEXT: a Ghost
    // field is ghost state, so only proof code may write it, and it costs nothing at run time.
    // After the line, self.free@ is the old set with x added; Verus knows contains(x) and that
    // every other value keeps its membership. Without it the set is unchanged.
    fn give_back(&mut self, x: u64)
        requires
            old(self).ok(),
            x < old(self).low,
        ensures
            final(self).ok(),
            final(self).free@ == old(self).free@.insert(x as nat),
    {
        proof { self.free@ = self.free@.insert(x as nat); }  // ◀ R7
        // ? assert(self.free@.contains(x as nat));
    }

    // R7 on a ghost Map: `proof { self.tags@ = self.tags@.remove(x as nat); }`. After the line,
    // x is no key of self.tags@ and every other key keeps its value. `insert` on a Map works the
    // same way (the key gets the new value).
    fn untag(&mut self, x: u64)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).tags@ == old(self).tags@.remove(x as nat),
    {
        proof { self.tags@ = self.tags@.remove(x as nat); }  // ◀ R7
        // ? assert(!self.tags@.contains_key(x as nat));
    }
}

// R8 · `assert forall|a: nat| look(m2, r, a) == look(m, r, a) by { lemma(.., a); }` changes the
// CONTEXT: a lemma about ONE address (r8_one, which needs a bit_vector step of its own), called
// for an arbitrary a, gives the fact for every address. Then two maps built by IMap::new from
// the two lookups are equal: `==` between maps written directly in an ensures is proved key by
// key (extensionality), and every key's value is now known to agree.
proof fn r8_one(m: Seq<u64>, m2: Seq<u64>, r: nat, a: nat)
    requires
        forall|i: nat| i < 16 ==> #[trigger] slot(m2, r, i) == 0,
        forall|i: nat| i < 16 ==> #[trigger] slot(m, r, i) == 0,
    ensures
        look(m2, r, a) == look(m, r, a),
{
    assert(0u64 & 1u64 == 0u64) by (bit_vector);
}

proof fn r8_all(m: Seq<u64>, m2: Seq<u64>, r: nat)
    requires
        forall|i: nat| i < 16 ==> #[trigger] slot(m2, r, i) == 0,
        forall|i: nat| i < 16 ==> #[trigger] slot(m, r, i) == 0,
    ensures
        IMap::new(|a: nat| a < 0x1_0000 && look(m2, r, a) is Some, |a: nat| look(m2, r, a)->Some_0)
            == IMap::new(|a: nat| a < 0x1_0000 && look(m, r, a) is Some, |a: nat| look(m, r, a)->Some_0),
{
    assert forall|a: nat| #[trigger] look(m2, r, a) == look(m, r, a) by { r8_one(m, m2, r, a); }  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: every entry of table f is valid and has the same writable bit as entry 0. A
// check loop (R2) whose second test compares masked words (R1); entry 0 is read before the loop.
fn w1_same_rights(mem: &Vec<u64>, f: u64) -> (ok: bool)
    requires
        (f + 1) * 16 <= mem.len(),
    ensures
        ok == forall|i: nat| i < 16 ==> valid(#[trigger] slot(mem@, f as nat, i))
            && writable(slot(mem@, f as nat, i)) == writable(slot(mem@, f as nat, 0)),
{
    let e0 = mem[(f * 16) as usize];
    for i in 0..16u64
        invariant
            (f + 1) * 16 <= mem.len(),
            e0 == slot(mem@, f as nat, 0),  // ◀ W1
            forall|k: nat| k < i ==> valid(#[trigger] slot(mem@, f as nat, k))
                && writable(slot(mem@, f as nat, k)) == writable(e0),
    {
        let e = mem[(f * 16 + i) as usize];
        assert(e == slot(mem@, f as nat, i as nat));  // ◀ W1
        if e & 1 == 0 {
            return false;
        }
        assert(e & 2u64 == e0 & 2u64 <==> writable(e) == writable(e0)) by (bit_vector);  // ◀ W1
        if e & 2 != e0 & 2 {
            return false;
        }
    }
    true
}

// W2 · R3 + R6: zeroing the leaf table t that only the valid top entry (g, j) names leaves
// every lookup that does not go through (g, j) unchanged. The leaf table a lookup reads is named
// by a valid top entry (an up(..) term the step writes, R3), and single says only (g, j) names
// t; same16 (R6) says every table but t kept its words.
proof fn w2_zero_unlinked(m: Seq<u64>, m2: Seq<u64>, tops: Set<nat>, root: nat, a: nat, g: nat, j: nat)
    requires
        single(m, tops),
        tops.contains(root),
        forall|f: nat, i: nat| tops.contains(f) && i < 16 && valid(#[trigger] slot(m, f, i))
            ==> (frame16(slot(m, f, i)) + 1) * 16 <= m.len(),
        (root + 1) * 16 <= m.len(),
        up(m, tops, g, j),
        same16(m, m2, frame16(slot(m, g, j))),
        !(root == g && (a / 4096) % 16 == j),
        root != frame16(slot(m, g, j)),
    ensures
        look(m2, root, a) == look(m, root, a),
{
    if valid(slot(m, root, (a / 4096) % 16)) {
        assert(up(m, tops, root, (a / 4096) % 16));  // ◀ W2
    }
}

} // verus!
