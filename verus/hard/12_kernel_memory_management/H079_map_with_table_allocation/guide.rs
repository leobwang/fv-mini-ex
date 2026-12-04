/* Guide for H079 (Map a page, allocating tables).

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
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H079_map_with_table_allocation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H079` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (M145's toy two-level table of
16-entry tables for 16-bit addresses, with one permission bit).
Assumed: M145 and M146 (the paging model, index bridges, exact usize casts, the frame step after
one write), E115 (a Ghost field updated in a proof block), and Verus basics: Vec, Option, Result,
`match`, `&mut self` methods with old/final, `assert(F) by (bit_vector) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// M145's toy two-level table. Physical memory is a flat Seq<u64>; table f holds the 16 words
// f*16 .. f*16+15, and slot(mem, f, i) is its entry i. An entry e is valid when bit 0 is set,
// writable when bit 1 is set, and names the frame in bits 8..23: frame16(e).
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

// The root table and every table a valid root entry names lie inside mem.
pub open spec fn tables_ok(mem: Seq<u64>, root: nat) -> bool {
    &&& mem.len() <= 0x100_0000_0000
    &&& (root + 1) * 16 <= mem.len()
    &&& forall|i: nat| i < 16 && valid(#[trigger] slot(mem, root, i)) ==> (frame16(slot(mem, root, i)) + 1) * 16 <= mem.len()
}

// A toy table as a struct, with ok() as its invariant.
pub struct Toy {
    pub mem: Vec<u64>,
    pub root: u64,
}

impl Toy {
    pub open spec fn ok(&self) -> bool {
        tables_ok(self.mem@, self.root as nat)
    }
}

// A meter counts ticks up to a limit; marks is ghost state: key -> the count when it was ticked.
pub struct Meter {
    pub count: u64,
    pub limit: u64,
    pub marks: Ghost<Map<nat, nat>>,
}

// A pool of spare table numbers. ok(mem) says every spare table is all zero in mem.
pub struct Pool {
    pub low: u64,
    pub free: Vec<u64>,
}

impl Pool {
    pub open spec fn ok(&self, mem: Seq<u64>) -> bool {
        forall|k: int, j: nat| 0 <= k < self.free.len() && j < 16 ==> #[trigger] slot(mem, self.free@[k] as nat, j) == 0
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(0u64 & 1u64 == 0u64) by (bit_vector);` changes the CONTEXT. A zeroed table holds
// the word 0, and valid(0) is `0 & 1 != 0`. Outside bit_vector `&` is an uninterpreted function,
// even on literals, so the verifier does not know that 0 is not a valid entry until a bit_vector
// assert says so.
proof fn r1_zero_root(mem: Seq<u64>, root: nat, a: nat)
    requires
        (root + 1) * 16 <= mem.len(),
        forall|i: nat| i < 16 ==> #[trigger] slot(mem, root, i) == 0,
    ensures
        look(mem, root, a) is None,
{
    // ? assert(!valid(0u64));
    assert(0u64 & 1u64 == 0u64) by (bit_vector);  // ◀ R1
}

// R2 · the frame step after a one-word write changes the CONTEXT (M146 R2): an assert forall
// over (f, j) with trigger slot(m2, f, j) that gives every slot of the new memory its value,
// with an `if` for the written slot. Old facts about slot(mem, ..) fire only on slot(mem, ..)
// terms; the step puts them next to the new ones.
proof fn r2_frame(mem: Seq<u64>, root: nat, i: nat, x: u64)
    requires
        tables_ok(mem, root),
        i < 16,
        !valid(x),
    ensures
        tables_ok(mem.update((root * 16 + i) as int, x), root),
{
    let m2 = mem.update((root * 16 + i) as int, x);
    // ? assert(slot(m2, root, i) == x);
    assert forall|f: nat, j: nat| j < 16 implies #[trigger] slot(m2, f, j) == if f == root && j == i { x } else { slot(mem, f, j) } by {}  // ◀ R2
}

// R3 · `proof { self.marks@ = self.marks@.insert(k, v); }` changes the CONTEXT: a Ghost<Map>
// field gets a new value in a proof block of a `&mut self` method (E115 R2 with a Map). Exec
// code never reads it.
impl Meter {
    fn r3_tick(&mut self, k: u64)
        requires
            old(self).count < old(self).limit,
        ensures
            final(self).count == old(self).count + 1,
            final(self).marks@ == old(self).marks@.insert(k as nat, old(self).count as nat),
    {
        let c = self.count;
        self.count = c + 1;
        proof { self.marks@ = self.marks@.insert(k as nat, c as nat); }  // ◀ R3
    }
}

// R4 · after a write, a fact about the OLD memory fires only on terms of the old memory. The new
// memory's slot(mem@, n, j) unfolds to an index into mem@, which the old pool fact (triggered by
// slot(old(mem)@, ..)) never sees. Naming the old term, `assert(slot(old(mem)@, n, j) == 0);`,
// changes the CONTEXT: the fact fires, and the write's update gives the new value.
fn r4_take(p: &mut Pool, mem: &mut Vec<u64>, x: u64) -> (n: u64)
    requires
        old(p).ok(old(mem)@),
        old(p).free.len() > 0,
        forall|k: int| 0 <= k < old(p).free.len() ==> #[trigger] old(p).free@[k] > 0,
        16 <= old(mem).len(),
    ensures
        forall|j: nat| j < 16 ==> #[trigger] slot(final(mem)@, n as nat, j) == 0,
{
    let n = p.free.pop().unwrap();
    mem.set(0, x);
    assert forall|j: nat| j < 16 implies #[trigger] slot(mem@, n as nat, j) == 0 by {
        // ? assert(slot(mem@, n as nat, j) == slot(old(mem)@, n as nat, j));
        assert(slot(old(mem)@, n as nat, j) == 0);  // ◀ R4
    }
    n
}

// R5 · `let ghost pre = *self;` names the whole struct before a change; after it,
// `proof { Toy::lemma(pre, *self, ..); }` calls a two-state lemma. Its `requires` are goals about
// pre and the current *self, its `ensures` become CONTEXT about *self. The lemma is checked on
// its own, with its own small context.
impl Toy {
    proof fn r5_clear_lemma(pre: Toy, post: Toy, i: nat)
        requires
            pre.ok(),
            i < 16,
            post.root == pre.root,
            post.mem@ == pre.mem@.update((pre.root * 16 + i) as int, 0u64),
        ensures
            post.ok(),
    {
        assert(0u64 & 1u64 == 0u64) by (bit_vector);
        assert forall|f: nat, j: nat| j < 16 implies #[trigger] slot(post.mem@, f, j) == if f == pre.root && j == i { 0u64 } else { slot(pre.mem@, f, j) } by {}
    }

    fn r5_clear(&mut self, i: u64)
        requires
            old(self).ok(),
            i < 16,
        ensures
            final(self).ok(),
    {
        let k = self.root * 16 + i;
        assert(k < self.mem.len());
        let ghost pre = *self;
        self.mem.set(k as usize, 0);
        // ? assert(self.ok());
        proof { Toy::r5_clear_lemma(pre, *self, i as nat); }  // ◀ R5
    }
}

// R6 · an exec read `let e = v[k];` gives e == v@[k], not slot(v@, f, j), even when k is f * 16 + j.
// A forall triggered by slot(v@, f, j) does not fire on it. `assert(e == slot(v@, f, 3));` names
// the word read as the spec accessor and changes the CONTEXT: here a "fresh tables are all zero"
// fact then shows that a valid word was not read from a fresh table.
fn r6_read(v: &Vec<u64>, f: u64, Ghost(fresh): Ghost<bool>) -> (b: bool)
    requires
        (f + 1) * 16 <= v.len(),
        fresh ==> forall|j: nat| j < 16 ==> #[trigger] slot(v@, f as nat, j) == 0,
    ensures
        b ==> !fresh,
{
    assert(0u64 & 1u64 == 0u64) by (bit_vector);
    let e = v[(f * 16 + 3) as usize];
    // ? assert(fresh ==> e == 0);
    assert(e == slot(v@, f as nat, 3));  // ◀ R6
    e & 1 != 0
}

// R7 · `let a = self.f()?;` on a Result is a return point: when f returns Err, the caller returns
// that Err at once, and its `ensures` must hold there with what f's `ensures` say about the Err
// case (the GOAL LIST gains one goal per `?`). The callee's Err clause is the step.
impl Pool {
    fn r7_take(&mut self) -> (r: Result<u64, ()>)
        ensures
            r is Ok ==> old(self).free.len() > 0 && final(self).free.len() == old(self).free.len() - 1,
            r is Err ==> old(self).free.len() == 0,  // ◀ R7
    {
        if self.free.len() == 0 {
            return Err(());
        }
        Ok(self.free.pop().unwrap())
    }

    fn r7_take_two(&mut self) -> (r: Result<(u64, u64), ()>)
        ensures
            r is Err ==> old(self).free.len() < 2,
    {
        let a = self.r7_take()?;
        let b = self.r7_take()?;
        Ok((a, b))
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: link a zeroed table g into an invalid root slot i. tables_ok holds and no
// lookup changes: an address that now reads the new link meets g's zero entries. (No valid root
// entry names the root itself, so the written slot is never read as a leaf entry.)
proof fn w1_link(mem: Seq<u64>, root: nat, i: nat, g: nat, e: u64)
    requires
        tables_ok(mem, root),
        i < 16,
        !valid(slot(mem, root, i)),
        g != root,
        (g + 1) * 16 <= mem.len(),
        forall|k: nat| k < 16 && valid(#[trigger] slot(mem, root, k)) ==> frame16(slot(mem, root, k)) != root,
        forall|j: nat| j < 16 ==> #[trigger] slot(mem, g, j) == 0,
        valid(e),
        frame16(e) == g,
    ensures
        tables_ok(mem.update((root * 16 + i) as int, e), root),
        forall|a: nat| #[trigger] look(mem.update((root * 16 + i) as int, e), root, a) == look(mem, root, a),
{
    let m2 = mem.update((root * 16 + i) as int, e);
    assert forall|f: nat, j: nat| j < 16 implies #[trigger] slot(m2, f, j) == if f == root && j == i { e } else { slot(mem, f, j) } by {}  // ◀ W1
    assert(0u64 & 1u64 == 0u64) by (bit_vector);  // ◀ W1
}

// W2 · R6 + R1: "unchanged, or fresh and all zero". A valid word read at slot 5 of table f rules
// out the fresh branch, so memory is unchanged. Name the word as slot(m1, f, 5) (R6) and say
// that 0 is not valid (R1).
proof fn w2_unchanged(m0: Seq<u64>, m1: Seq<u64>, f: nat, k: int)
    requires
        m1 == m0 || forall|j: nat| j < 16 ==> #[trigger] slot(m1, f, j) == 0,
        k == f * 16 + 5,
        0 <= k < m1.len(),
        valid(m1[k]),
    ensures
        m1 == m0,
{
    assert(m1[k] == slot(m1, f, 5));  // ◀ W2
    assert(0u64 & 1u64 == 0u64) by (bit_vector);  // ◀ W2
}

} // verus!
