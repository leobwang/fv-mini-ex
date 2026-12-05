/* Guide for H124 (KV-cache offload never reads a block in flight).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H124_kv_offload_rdma/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H124` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a hotel: guests, rooms and a
tab, no blocks, no GPU, no transfers).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, usize, Vec and v@,
v.set and v.push, &mut parameters with old/final, spec fn, proof fn, assert forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A hotel. stay[k] says where guest k is: Out, or In(r), in room r. taken[r] is the hotel's
// bookkeeping bit for room r, and tab@[k] is guest k's bill, a ghost number.
#[derive(Clone, Copy)]
enum Stay {
    Out,
    In(usize),
}

// The room a stay names, or -1 for none.
spec fn room_of(s: Stay) -> int {
    match s {
        Stay::Out => -1,
        Stay::In(r) => r as int,
    }
}

// No guest is in room r.
spec fn vacant(stay: Seq<Stay>, r: int) -> bool {
    forall|k: int| 0 <= k < stay.len() ==> room_of(#[trigger] stay[k]) != r
}

struct Hotel {
    stay: Vec<Stay>,
    taken: Vec<bool>,
    tab: Ghost<Seq<int>>,
}

impl Hotel {
    // The hotel's invariant: every room a guest names is in range and taken, and every taken
    // room is named by some guest.
    spec fn ok(&self) -> bool {
        &&& forall|k: int| 0 <= k < self.stay.len() ==> room_of(#[trigger] self.stay[k]) < self.taken.len()
        &&& forall|k: int| 0 <= k < self.stay.len() && room_of(#[trigger] self.stay[k]) >= 0
            ==> self.taken[room_of(self.stay[k])]
        &&& forall|r: int| 0 <= r < self.taken.len() && #[trigger] self.taken[r]
            ==> exists|k: int| 0 <= k < self.stay.len() && room_of(#[trigger] self.stay[k]) == r
    }
}

// ==== Part R ==================================================================================

// R1 · `match v[i] { Stay::In(x) => …, Stay::Out => … }` on a Copy enum changes the CONTEXT: in
// each arm the verifier knows that v[i] is that variant, with x its payload. A spec fn with a
// `match` (room_of) unfolds on a known variant by itself. `#[derive(Clone, Copy)]` is what lets
// `let s = v[i];` copy an entry out (without it: E0507, "cannot move out of index"); a match
// that binds only usize payloads, as here, compiles either way.
fn r1_room(v: &Vec<Stay>, i: usize) -> (r: Option<usize>)
    requires
        i < v.len(),
    ensures
        r == match v[i as int] {
            Stay::In(x) => Some(x),
            Stay::Out => None::<usize>,
        },
{
    match v[i] {
        Stay::In(x) => {
            // ? assert(v[i as int] == Stay::In(x));
            // ? assert(room_of(v[i as int]) == x);
            Some(x)
        }
        Stay::Out => None,
    }
}

// R2 · `proof { h.tab@ = h.tab@.update(i as int, amt@); }` changes the CONTEXT: a Ghost field is
// written only in ghost code, and afterwards `h.tab@` is the new sequence. Nothing else changes.
fn r2_charge(h: &mut Hotel, i: usize, amt: Ghost<int>)
    requires
        i < old(h).tab@.len(),
    ensures
        final(h).tab@ == old(h).tab@.update(i as int, amt@),
        final(h).stay@ == old(h).stay@,
{
    proof { h.tab@ = h.tab@.update(i as int, amt@); }  // ◀ R2
}

// R3 · `let ghost pre = *self;` then `proof { lemma(pre, *self); }` changes the CONTEXT: pre names
// the whole state before the changes, and the lemma's `ensures` about the state after them
// become known. This is how a method hands "the invariant is kept" to a two-state lemma.
impl Hotel {
    fn arrive(&mut self)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).stay@ == old(self).stay@.push(Stay::Out),
    {
        let ghost pre = *self;
        self.stay.push(Stay::Out);
        proof { r4_arrive(pre, *self); }  // ◀ R3
    }
}

// R4 · a bridging `assert forall|k| … implies post.stay[k] == pre.stay[k] by {}` changes the
// CONTEXT. ok(post) quantifies over post.stay, while the facts from ok(pre) fire only on terms
// pre.stay[k]. Saying which entries did not change connects the two: here every old guest is
// where it was, so the witness k of pre's `exists` is a witness for post too.
proof fn r4_arrive(pre: Hotel, post: Hotel)
    requires
        pre.ok(),
        post.stay@ == pre.stay@.push(Stay::Out),
        post.taken == pre.taken,
    ensures
        post.ok(),
{
    // ? assert(post.ok());
    assert forall|k: int| 0 <= k < pre.stay.len() implies post.stay[k] == pre.stay[k] by {}  // ◀ R4
}

// R5 · a goal `exists|k| P(k)` changes with a WITNESS: the verifier does not search for one, it
// tries only the terms already present that match the exists's trigger. An assert that mentions
// the term at the witness (room_of(s2[i])) supplies it. After `update` the term s2[i] is new, so
// nothing else mentions it.
proof fn r5_witness(s1: Seq<Stay>, s2: Seq<Stay>, i: int, r: usize)
    requires
        0 <= i < s1.len(),
        s2 == s1.update(i, Stay::In(r)),
    ensures
        exists|k: int| 0 <= k < s2.len() && room_of(s2[k]) == r,
{
    // ? assert(exists|k: int| 0 <= k < s2.len() && room_of(s2[k]) == r);
    assert(room_of(s2[i]) == r);  // ◀ R5
}

// R6 · a forall in the CONTEXT whose body is an exists (ok's last conjunct) fires only at a term
// taken[r]. To prove "room r is not vacant" for every r, mention taken[r] inside the assert
// forall: the exists then names a guest in room r, which refutes vacant's forall.
fn r6_full(h: &Hotel)
    requires
        h.ok(),
        forall|r: int| 0 <= r < h.taken.len() ==> h.taken[r],
    ensures
        forall|r: int| 0 <= r < h.taken.len() ==> !vacant(h.stay@, r),
{
    assert forall|r: int| 0 <= r < h.taken.len() implies !vacant(h.stay@, r) by {
        // ? assert(!vacant(h.stay@, r));
        assert(h.taken[r]);  // ◀ R6
    }
}

// R7 · a search loop with an early `return Some(i)` changes the GOAL LIST: the `return` proves
// the Some clause from the test it is under, and the code after the loop proves the None clause
// from the invariant at i = v.len(). The invariant says what the scanned part is like.
fn r7_first_zero(v: &Vec<u8>) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < v.len() && v[i as int] == 0,
        r is None ==> forall|i: int| 0 <= i < v.len() ==> v[i] != 0,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != 0,  // ◀ R7
    {
        if v[i] == 0 {
            return Some(i);
        }
    }
    None
}

// ==== Part W ==================================================================================

// W1 · R4 + R5: guest i checks in to room r, which was not taken. The bridge covers every guest
// but i; the witness covers the room that i now names.
proof fn w1_check_in(pre: Hotel, post: Hotel, i: int, r: usize)
    requires
        pre.ok(),
        0 <= i < pre.stay.len(),
        pre.stay[i] is Out,
        r < pre.taken.len(),
        !pre.taken[r as int],
        post.stay@ == pre.stay@.update(i, Stay::In(r)),
        post.taken@ == pre.taken@.update(r as int, true),
    ensures
        post.ok(),
{
    assert forall|k: int| 0 <= k < post.stay.len() && k != i implies post.stay[k] == pre.stay[k] by {}  // ◀ W1
    assert(room_of(post.stay[i]) == r);  // ◀ W1
}

// W2 · R6 + R7: find a vacant room, or show that there is none. The loop scans the bits (R7); a
// false bit is vacant by ok's second conjunct, with no step; when every bit is true, the assert
// forall that mentions taken[y] (R6) refutes vacant for every room.
fn w2_find_vacant(h: &Hotel) -> (r: Option<usize>)
    requires
        h.ok(),
    ensures
        r matches Some(x) ==> x < h.taken.len() && vacant(h.stay@, x as int),
        r is None ==> forall|x: int| 0 <= x < h.taken.len() ==> !vacant(h.stay@, x),
{
    for x in 0..h.taken.len()
        invariant
            h.ok(),
            forall|y: int| 0 <= y < x ==> h.taken[y],  // ◀ W2
    {
        if !h.taken[x] {
            return Some(x);
        }
    }
    assert forall|y: int| 0 <= y < h.taken.len() implies !vacant(h.stay@, y) by {
        assert(h.taken[y]);  // ◀ W2
    }
    None
}

} // verus!
