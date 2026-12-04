// M156 | Frame reference counts | 20 min | recursive count spec on Seq, induction lemma over Seq::remove, count == 0 iff absent (choose a witness), lemma lifted by assert forall, overflow test before + 1, Vec::set, Ghost<Seq<nat>> field, Ghost<int> parameter
// GOAL
//   Linux keeps one reference count per physical frame (4 KiB page): get_page adds a reference,
//   put_page drops one, and the frame is freed when its count reaches 0. Here frames are numbered
//   0 .. N - 1 with N = cnt.len(), and cnt[f]: u32 is frame f's count. The ghost sequence maps
//   (proof-only state) lists the frame of every live reference, one entry each, and count(s, f) is
//   the number of entries of s equal to f. wf() says every entry of maps is < N and
//   cnt[f] == count(maps, f) for every frame f < N. get(f), for a frame that already has a
//   reference, returns Err(()) exactly when cnt[f] == u32::MAX (then nothing changes), and
//   otherwise Ok(()) with f appended to maps. put(f, i) drops the reference maps[i] == f, where i
//   is a ghost index (it exists only in proofs): maps loses entry i, and the result is true exactly
//   when no entry of maps equals f any more (the last reference is gone and the frame may be freed:
//   no leak, no early free). Both keep wf() and N.
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn count(s: Seq<nat>, f: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), f) + if s.last() == f { 1nat } else { 0nat } }
}

struct RefTable {
    cnt: Vec<u32>,
    maps: Ghost<Seq<nat>>,
}

impl RefTable {
    spec fn wf(&self) -> bool {
        &&& forall|k: int| 0 <= k < self.maps@.len() ==> #[trigger] self.maps@[k] < self.cnt.len()
        &&& forall|f: nat| f < self.cnt.len() ==> #[trigger] self.cnt@[f as int] == count(self.maps@, f)
    }
}
// END SPEC

// WHY: count peels the LAST entry, so the induction case must see s.remove(i) without its last
// entry as s.drop_last() with entry i removed; the verifier does not see that by itself.
proof fn lemma_count_remove(s: Seq<nat>, i: int, f: nat)
    requires
        0 <= i < s.len(),
    ensures
        count(s, f) == count(s.remove(i), f) + if s[i] == f { 1nat } else { 0nat },
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_count_remove(s.drop_last(), i, f);
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
    }
}

proof fn lemma_count_zero(s: Seq<nat>, f: nat)
    ensures
        count(s, f) == 0 <==> !s.contains(f),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_zero(s.drop_last(), f);
        if s.contains(f) && s.last() != f {
            // WHY: contains is an exists; the verifier needs the index in s.drop_last() named.
            let k = choose|k: int| 0 <= k < s.len() && s[k] == f;
            assert(s.drop_last()[k] == f);
        }
    }
}

impl RefTable {
    /* SKELETON · get
      1. Read c = self.cnt[f as usize]. The requires give f < cnt.len(), so the read and the
         cast need no proof.
      2. If c == u32::MAX, return Err(()) at once: nothing has changed, which is the Err arm.     R1
      3. Otherwise write c + 1 back with self.cnt.set. The test in step 2 makes `+ 1` safe.
      4. In a proof block, name the old maps (let s = self.maps@;) and append f to the ghost
         maps. wf() for the new state needs count(maps', g) unfolded one level for every frame
         g, which needs one =~= assert: maps' without its last entry is s.                    R2 W1
      5. Return Ok(()). Steps 3 and 4 may come in either order.
      Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on `c + 1`.
      Without the =~= assert of step 4: "postcondition not satisfied" on `final(self).wf()`.
      Without step 4's proof block: "postcondition not satisfied" on `final(self).wf()` and on
      the `match r` clause.
    */
// BEGIN SPEC
    fn get(&mut self, f: u64) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            f < old(self).cnt.len(),
            old(self).cnt@[f as int] > 0,
        ensures
            final(self).wf(),
            final(self).cnt.len() == old(self).cnt.len(),
            match r {
                Ok(_) => final(self).maps@ == old(self).maps@.push(f as nat),
                Err(_) => old(self).cnt@[f as int] == u32::MAX && *final(self) == *old(self),
            },
// END SPEC
    {
        let c = self.cnt[f as usize];
        if c == u32::MAX {
            return Err(());
        }
        self.cnt.set(f as usize, c + 1);
        proof {
            let s = self.maps@;
            self.maps@ = s.push(f as nat);
            // WHY: unfolds count(maps', g) one level for every frame g.
            assert(self.maps@.drop_last() =~= s);
        }
        Ok(())
    }

    /* SKELETON · put
      Two lemmas first, written after the first END SPEC and above the second `impl RefTable`
      (the one with get), outside the spec regions. Each is an induction on s that peels the
      last entry, as count does: decreases s.len(), and a recursive call at s.drop_last() is
      the induction hypothesis.
      1. lemma_count_remove(s, i, f), for 0 <= i < s.len(): dropping entry i lowers count(., f)
         by one when s[i] == f and leaves it alone otherwise, written as one equation
         count(s, f) == count(s.remove(i), f) + (an `if` on s[i] == f giving 1nat or 0nat).
         Case i < s.len() - 1: the recursive call, and one =~= assert that "remove entry i, then
         drop the last entry" equals "drop the last entry, then remove entry i". Case
         i == s.len() - 1: nothing to write (the verifier knows s.remove(i) is s.drop_last()).  R3
      2. lemma_count_zero(s, f): count(s, f) == 0 <==> !s.contains(f). After the recursive
         call, one case needs help: s contains f but s.last() != f. Choose the index k where
         f sits and assert that s.drop_last()[k] == f.                                         R4
      Then the body:
      3. let ghost s = self.maps@; then, in a proof block, lift lemma_count_remove(s, i, g) to
         every frame g with assert forall, #[trigger] on count(s, g).                          R5
      4. c = self.cnt[f as usize] - 1. No underflow: wf() gives cnt[f] == count(s, f), and
         step 3 at g == f says that is at least 1, since s[i] == f. wf() also gives f < N
         (maps[i] < N), so the read and the cast need nothing.
      5. Write c back with self.cnt.set, and set the ghost maps to s.remove(i).
      6. Call lemma_count_zero at s.remove(i) and f: now c == 0 exactly when no entry of the
         new maps is f. Return c == 0. The call may go anywhere after `let ghost s`.
      Checkpoints. Without step 3's assert forall: "possible arithmetic underflow/overflow" on
      `self.cnt[f as usize] - 1` and "postcondition not satisfied" on `final(self).wf()`. With
      the lemma called only at f instead: "postcondition not satisfied" on `final(self).wf()`
      (the other frames). Without step 6: "postcondition not satisfied" on
      `last <==> !final(self).maps@.contains(f as nat)`. Without the ghost update of step 5:
      "postcondition not satisfied" on `final(self).wf()` and on
      `final(self).maps@ == old(self).maps@.remove(i)`. In lemma_count_remove, without the =~=
      assert or without the recursive call, and in lemma_count_zero, without the witness
      assert: "postcondition not satisfied" on that lemma's ensures.
    */
// BEGIN SPEC
    fn put(&mut self, f: u64, Ghost(i): Ghost<int>) -> (last: bool)
        requires
            old(self).wf(),
            0 <= i < old(self).maps@.len(),
            old(self).maps@[i] == f as nat,
        ensures
            final(self).wf(),
            final(self).cnt.len() == old(self).cnt.len(),
            final(self).maps@ == old(self).maps@.remove(i),
            last <==> !final(self).maps@.contains(f as nat),
// END SPEC
    {
        let ghost s = self.maps@;
        proof {
            // WHY: every frame's count must be known after the remove, not only f's.
            assert forall|g: nat| #[trigger] count(s, g) == count(s.remove(i), g) + if s[i] == g { 1nat } else { 0nat } by {
                lemma_count_remove(s, i, g);
            }
            lemma_count_zero(s.remove(i), f as nat);
        }
        let c = self.cnt[f as usize] - 1;
        self.cnt.set(f as usize, c);
        proof { self.maps@ = s.remove(i); }
        c == 0
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. get is R1's test, then set, then W1's ghost push with R2's =~= assert. put needs two facts
    about count that only an induction proves: how s.remove(i) changes a count (R3, with remove in
    place of update) and count == 0 <==> !contains (R4's witness, inside an induction). Lift the
    first to every frame (R5) before the subtraction.
H2. lemma_count_remove(s: Seq<nat>, i: int, f: nat) requires 0 <= i < s.len(), ensures
    count(s, f) == count(s.remove(i), f) + if s[i] == f { 1nat } else { 0nat }; for
    i < s.len() - 1 recurse on s.drop_last() and commute remove with drop_last by =~=.
    lemma_count_zero(s: Seq<nat>, f: nat) ensures count(s, f) == 0 <==> !s.contains(f); recurse on
    s.drop_last(); if s.contains(f) and s.last() != f, the witness k is also an index of
    s.drop_last(). put: lift lemma_count_remove over g, subtract, set, ghost remove,
    lemma_count_zero(s.remove(i), f as nat), return c == 0.
H3. assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
    let k = choose|k: int| 0 <= k < s.len() && s[k] == f;  assert(s.drop_last()[k] == f);
    assert forall|g: nat| #[trigger] count(s, g) == count(s.remove(i), g) + if s[i] == g { 1nat } else { 0nat } by {
        lemma_count_remove(s, i, g);
    }
    get: proof { let s = self.maps@; self.maps@ = s.push(f as nat); assert(self.maps@.drop_last() =~= s); }
*/
