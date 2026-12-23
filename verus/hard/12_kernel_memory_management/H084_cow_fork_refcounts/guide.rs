/* Guide for H084 (Copy-on-write fork).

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
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H084_cow_fork_refcounts/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H084` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>` (the learner's settings, without the frozen-spec check).
  - `./check verus H084` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H084` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a count of equal entries, a
pool of 3-word records with a list of free record ids).
Assumed: Verus basics (fn, spec fn, proof fn, requires/ensures, for loops with invariants, Vec and
v@, Option and match, structs with a wf-style predicate), and M156's entries: a count spec that
peels the last entry, an induction lemma with decreases and a recursive call, `=~=` on sequences,
and a witness with `choose`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) is the sum of the entries of s; tally(s, x) is how many entries of s equal x. Both
// peel off the LAST entry, as most recursive spec fns on sequences do.
pub open spec fn total(s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

pub open spec fn tally(s: Seq<u32>, x: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { tally(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat } }
}

// half(v, h, q) is entry q of half h (h = 0 or 1) of an 8-entry sequence: v[h * 4 + q].
pub open spec fn half(v: Seq<u32>, h: int, q: int) -> u32 {
    v[h * 4 + q]
}

// A pool of 4 records of 3 words each: record r is recs[r * 3 .. r * 3 + 3], and spare lists the
// ids of the spare records, none twice (every tally at most 1).
pub struct Pool {
    pub recs: Vec<u32>,
    pub spare: Vec<u32>,
}

impl Pool {
    pub open spec fn ok(&self) -> bool {
        &&& self.recs.len() == 12
        &&& forall|x: u32| #[trigger] tally(self.spare@, x) <= 1
        &&& forall|i: int| 0 <= i < self.spare.len() ==> #[trigger] self.spare@[i] < 4
    }
}

// ==== Part R ==================================================================================

// R1 · an induction lemma about s.update(i, x) changes the GOAL in the induction case: total
// peels the last entry, so the verifier must see that "update entry i, then drop the last entry"
// is "drop the last entry, then update entry i" (for i below the last index) before the
// induction hypothesis at s.drop_last() applies. `=~=` makes it compare the two element by
// element. At the last index, updating then dropping gives just s.drop_last().
proof fn r1_total_update(s: Seq<nat>, i: int, x: nat)
    requires
        0 <= i < s.len(),
    ensures
        total(s.update(i, x)) + s[i] == total(s) + x,
    decreases s.len(),
{
    if i < s.len() - 1 {
        r1_total_update(s.drop_last(), i, x);
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R1
    } else {
        // ? assert(total(s.update(i, x)) == total(s.drop_last()) + x);
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R1
    }
}

// R2 · a lemma whose ensures is a FORALL (over every value x) changes the GOAL LIST of its
// callers: one call gives the fact at every x, so a caller never lifts it with assert forall.
// In its own induction the hypothesis is a forall too, and it is used only at a term matching
// its trigger, here tally(s.drop_last().remove(i), x). Inside `assert forall|x| … by { … }`,
// an assert that mentions that term at x supplies the instance.
proof fn r2_tally_remove(s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        forall|x: u32| (#[trigger] tally(s.remove(i), x)) + (if s[i] == x { 1nat } else { 0nat }) == tally(s, x),
    decreases s.len(),
{
    if i < s.len() - 1 {
        r2_tally_remove(s.drop_last(), i);
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert forall|x: u32| (#[trigger] tally(s.remove(i), x)) + (if s[i] == x { 1nat } else { 0nat }) == tally(s, x) by {
            assert(tally(s.drop_last().remove(i), x) + (if s[i] == x { 1nat } else { 0nat }) == tally(s.drop_last(), x));  // ◀ R2
        }
        // ? assert(tally(s.remove(i), s[i]) + 1 == tally(s, s[i]));
    } else {
        assert(s.remove(i) =~= s.drop_last());
    }
}

// R3 · a lemma about EVERY index (ensures forall|j| … s[j] …) proved by induction changes the
// GOAL: the hypothesis speaks of s.drop_last()[j], the goal of s[j]. The verifier does not
// connect the two by itself; an assert forall saying they agree below the last index does.
// Here every entry is at most the total, so a total of 0 means every entry is 0.
proof fn r3_entry_le_total(s: Seq<nat>)
    ensures
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] <= total(s),
    decreases s.len(),
{
    if s.len() > 0 {
        r3_entry_le_total(s.drop_last());
        assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}  // ◀ R3
    }
}

// R4 · the trigger of a forall over an OFFSET index decides where it is used. An invariant
// `forall|q| … v@[4 + q] == v@[q]` with the trigger v@[q] fires only on a term v@[q]. The goal
// below unfolds to v@[1 * 4 + q] and old(v)@[0 * 4 + q]; it never mentions the new v@[q].
// `#![trigger …]` lines give a forall several triggers, any one of which fires it.
fn r4_mirror(v: &mut Vec<u32>)
    requires
        old(v).len() == 8,
    ensures
        final(v).len() == 8,
        forall|q: int| 0 <= q < 4 ==> #[trigger] half(final(v)@, 1, q) == half(old(v)@, 0, q),
{
    for p in 0..4usize
        invariant
            v.len() == 8,
            forall|q: int| 0 <= q < 4 ==> #[trigger] v@[q] == old(v)@[q],
            forall|q: int|
                #![trigger v@[q]]
                #![trigger v@[4 + q]]  // ◀ R4
                0 <= q < p ==> v@[4 + q] == v@[q],
    {
        let x = v[p];
        v.set(4 + p, x);
    }
}

// R5 · a loop inside a `&mut self` method sees, of self, only what its invariants say about the
// fields the loop writes, so a wf-style predicate (here ok()) goes in the invariant; old(self)
// there is self at the method's start. A field the loop never writes keeps its value.
impl Pool {
    fn r5_clear(&mut self)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            forall|i: int| 0 <= i < 12 ==> final(self).recs@[i] == 0,
    {
        for i in 0..12usize
            invariant
                self.ok(),  // ◀ R5
                forall|k: int| 0 <= k < i ==> #[trigger] self.recs@[k] == 0,
        {
            self.recs.set(i, 0);
            // ? assert(self.spare@ == old(self).spare@);
        }
    }
}

// R6 · a goal `t.contains(x)` needs a WITNESS: an assert naming an index of t where x sits. For
// t = s.subrange(1, n) (s without its first entry), the index of x in s, minus one. `choose`
// names that index from the known `s.contains(x)`. The other direction needs no help: an entry
// of the subrange is an entry of s, and it is not s[0], since s has no duplicates.
proof fn r6_drop_first(s: Seq<u32>, x: u32)
    requires
        s.len() > 0,
        s.no_duplicates(),
    ensures
        s.subrange(1, s.len() as int).contains(x) <==> (s.contains(x) && x != s[0]),
{
    if s.contains(x) && x != s[0] {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        // ? assert(s.subrange(1, s.len() as int).contains(x));
        assert(s.subrange(1, s.len() as int)[i - 1] == x);  // ◀ R6
    }
}

// R7 · `v.pop()` changes the CONTEXT: it returns Some(the old last entry), and v@ becomes the old
// v@ without it. The verifier relates the new v@ to `s.drop_last()` (s the old v@) only when a
// line mentions s.drop_last() outside a quantifier. A lemma whose forall is triggered on
// `tally(s.drop_last(), x)` mentions it only inside the forall, so it never fires on v@ until
// `assert(v@ == s.drop_last());` puts the term in. Here: a list in which no value occurs twice
// (every tally at most 1) still has none after a pop.
proof fn r7_tally_drop(s: Seq<u32>)
    requires
        s.len() > 0,
    ensures
        forall|x: u32| #[trigger] tally(s.drop_last(), x) <= tally(s, x),
{
}

fn r7_take(v: &mut Vec<u32>) -> (t: u32)
    requires
        old(v).len() > 0,
        forall|x: u32| #[trigger] tally(old(v)@, x) <= 1,
    ensures
        forall|x: u32| #[trigger] tally(final(v)@, x) <= 1,
{
    let ghost s = v@;
    proof { r7_tally_drop(s); }
    let t = v.pop().unwrap();
    // ? assert(t == s.last());
    assert(v@ == s.drop_last());  // ◀ R7
    t
}

// R8 · a loop that copies a WINDOW of a Vec keeps two invariants: every entry outside the part
// written so far is unchanged, and the part written so far is right. Each `set` changes one
// entry, so both survive one more step. Write the "outside" one as a negated range, and restate
// the parameters' bounds (the function's requires are not known inside a loop).
fn r8_copy_record(v: &mut Vec<u32>, a: usize, b: usize)
    requires
        old(v).len() == 12,
        a < 4,
        b < 4,
    ensures
        final(v).len() == 12,
        forall|i: int| 0 <= i < 3 ==> #[trigger] final(v)@[b * 3 + i] == old(v)@[a * 3 + i],
        forall|i: int| 0 <= i < 12 && !(b * 3 <= i < b * 3 + 3) ==> #[trigger] final(v)@[i] == old(v)@[i],
{
    for j in 0..3usize
        invariant
            v.len() == 12,
            a < 4,
            b < 4,
            forall|i: int| 0 <= i < 12 && !(b * 3 <= i < b * 3 + j) ==> #[trigger] v@[i] == old(v)@[i],  // ◀ R8
            forall|i: int| 0 <= i < j ==> #[trigger] v@[b * 3 + i] == old(v)@[a * 3 + i],  // ◀ R8
    {
        let x = v[a * 3 + j];
        v.set(b * 3 + j, x);
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 on tally: a value counted once sits at one index only. First the zero case of a
// tally (R3's shape: an assert forall that s and s.drop_last() agree), then remove entry k with
// R2's lemma: the tally of s[k] drops to 0, so no other entry equals it. Entry j of s is entry
// j or j - 1 of s.remove(k).
proof fn w1_tally_zero(s: Seq<u32>, x: u32)
    ensures
        tally(s, x) == 0 ==> forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] != x,
    decreases s.len(),
{
    if s.len() > 0 {
        w1_tally_zero(s.drop_last(), x);  // ◀ W1
        assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}  // ◀ W1
    }
}

proof fn w1_only_one(s: Seq<u32>, k: int, j: int)
    requires
        0 <= k < s.len(),
        0 <= j < s.len(),
        j != k,
        tally(s, s[k]) == 1,
    ensures
        s[j] != s[k],
{
    r2_tally_remove(s, k);  // ◀ W1
    w1_tally_zero(s.remove(k), s[k]);  // ◀ W1
    if j < k {
        assert(s.remove(k)[j] == s[j]);  // ◀ W1
    } else {
        assert(s.remove(k)[j - 1] == s[j]);  // ◀ W1
    }
}

// W2 · R7 + R8 + R5: take a spare record id t and copy record src into it. The popped id is < 4
// and is not src (ok() and the requires at the old list); ok()'s tally clause holds for the new
// list once the verifier sees it as the old one's drop_last (R7); the copy loop is R8's.
impl Pool {
    fn w2_clone(&mut self, src: usize) -> (t: u32)
        requires
            old(self).ok(),
            src < 4,
            old(self).spare.len() > 0,
            !old(self).spare@.contains(src as u32),
        ensures
            final(self).ok(),
            t < 4,
            t != src,
            forall|i: int| 0 <= i < 3 ==> #[trigger] final(self).recs@[t * 3 + i] == old(self).recs@[src * 3 + i],
    {
        let ghost s = self.spare@;
        proof { r7_tally_drop(s); }
        let t = self.spare.pop().unwrap();
        assert(self.spare@ == s.drop_last());  // ◀ W2
        let tu = t as usize;
        let ghost r0 = self.recs@;
        for j in 0..3usize
            invariant
                self.ok(),  // ◀ W2
                tu < 4,
                src < 4,
                forall|i: int| 0 <= i < 12 && !(tu * 3 <= i < tu * 3 + j) ==> #[trigger] self.recs@[i] == r0[i],
                forall|i: int| 0 <= i < j ==> #[trigger] self.recs@[tu * 3 + i] == r0[src * 3 + i],  // ◀ W2
        {
            let x = self.recs[src * 3 + j];
            self.recs.set(tu * 3 + j, x);
        }
        t
    }
}

} // verus!
