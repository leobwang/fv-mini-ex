// M176 | Learning switch never reflects | 15-20 min | &mut self method, backward search along a drop_last spec, induction lemma over Seq::update, assert forall, distinct-keys table, enum result
// GOAL
//   One frame through an IEEE 802.1D learning bridge (a switch). Subset: no aging timer, no
//   spanning tree, no VLANs, an unbounded MAC table. The table macs is a Vec of (MAC address, port)
//   pairs; well_formed(t) says every MAC is below 2^48 (48-bit addresses) and no MAC appears twice.
//   lookup(t, k) is the port that t gives MAC k, or None when k is absent; it searches t from the
//   end (drop_last). A frame from MAC src, arriving on port in_port, addressed to MAC dst: handle
//   first LEARNS (src now maps to in_port, every other MAC keeps its port), then FORWARDS by the
//   updated table: Port(q) when dst is at a port q other than in_port, Filter (drop the frame) when
//   dst is at in_port, Flood (send on every port but in_port) when dst is unknown. Hence the last
//   ensures: the switch never sends a frame back out of the port it came in on. find(t, k), the
//   table search handle uses, returns k's position in t, or None when no entry has key k.
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Fwd {
    Port(u8),
    Flood,
    Filter,
}

struct Switch {
    macs: Vec<(u64, u8)>,
}

spec fn well_formed(t: Seq<(u64, u8)>) -> bool {
    &&& forall|i: int| 0 <= i < t.len() ==> t[i].0 < 0x1_0000_0000_0000
    &&& forall|i: int, j: int| 0 <= i < j < t.len() ==> t[i].0 != t[j].0
}

spec fn lookup(t: Seq<(u64, u8)>, k: u64) -> Option<u8>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else if t.last().0 == k {
        Some(t.last().1)
    } else {
        lookup(t.drop_last(), k)
    }
}
// END SPEC

/* SKELETON · find
  Return the position of key k in the table t, or None. The ensures follows lookup.
  1. Scan from the END: i: usize from t.len() down to 0, with `while i > 0` and decreases i.
     That is the order lookup searches in, so a hit at i - 1 gives lookup(t, k) == Some(…) by
     one unfolding, with no lemma about distinct keys. Return Some(i - 1) on a hit.            R1
  2. Invariants, in words:
       i is at most t.len()                                   the scan position              R1
       lookup on all of t equals lookup on t[0..i]            the unscanned part decides     R1
       no entry at position i or later has key k              the second half of None        R1
  3. Before the loop, tell the verifier that t[0..t.len()] is t (=~=). In the body, before the
     test, that t[0..i] without its last entry is t[0..i-1] (=~=).                             R1
  4. After the loop i == 0, and lookup on the empty prefix is None.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the =~= before the
  loop: "invariant not satisfied before loop" on the lookup invariant. Without the =~= in the
  body: "invariant not satisfied at end of loop body" on the same invariant. Without the "no
  entry at position i or later" invariant: "postcondition not satisfied", with ✘ on the key
  test `!(old(t).view().index(j).0 == old(k))`.
*/
// BEGIN SPEC
fn find(t: &Vec<(u64, u8)>, k: u64) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < t.len() && t[i as int].0 == k && lookup(t@, k) == Some(t[i as int].1),
            None => lookup(t@, k) is None && forall|j: int| 0 <= j < t.len() ==> t[j].0 != k,
        },
// END SPEC
{
    // WHY: scanning from the end follows lookup's own recursion: no lemma about distinct keys.
    let mut i = t.len();
    assert(t@.subrange(0, i as int) =~= t@);
    while i > 0
        invariant
            i <= t.len(),
            lookup(t@, k) == lookup(t@.subrange(0, i as int), k),
            forall|j: int| i <= j < t.len() ==> t[j].0 != k,
        decreases i,
    {
        assert(t@.subrange(0, i as int).drop_last() =~= t@.subrange(0, i - 1));
        if t[i - 1].0 == k {
            return Some(i - 1);
        }
        i = i - 1;
    }
    None
}

// WHY: well_formed is what makes the last key differ from k when i is not the last index.
proof fn lemma_learn(t: Seq<(u64, u8)>, i: int, k: u64, p: u8, q: u64)
    requires
        well_formed(t),
        0 <= i < t.len(),
        t[i].0 == k,
    ensures
        lookup(t.update(i, (k, p)), q) == if q == k { Some(p) } else { lookup(t, q) },
    decreases t.len(),
{
    if i < t.len() - 1 {
        assert(t.update(i, (k, p)).drop_last() =~= t.drop_last().update(i, (k, p)));
        lemma_learn(t.drop_last(), i, k, p, q);
    } else {
        assert(t.update(i, (k, p)).drop_last() =~= t.drop_last());
    }
}

impl Switch {
    /* SKELETON · handle
      1. Write a proof fn above `impl Switch` (yours: any name and contract that works): under
         well_formed(t), with t[i].0 == k, the table t.update(i, (k, p)) gives a MAC q the port
         Some(p) when q == k, and lookup(t, q) otherwise. Induction on t.len() (decreases), two
         cases: i is the last index, or it is not and then update and drop_last commute and you
         recurse on t.drop_last(). Distinct keys (well_formed) say the last key is not k.      R2
      2. Learn. find src. Found at i: lift the lemma from one q to every q with
         assert forall … by { lemma(…) } in a proof block, then self.macs.set(i, (src, in_port)). R3
      3. Not found: self.macs.push((src, in_port)). lookup on the pushed table unfolds once the
         verifier knows that the pushed table without its last entry is the old one (R4).
         well_formed survives the push because src is fresh: the second half of find's None (R5).
                                                                                           R4, R5
      4. Forward. find dst in the updated table; return Port(q), Filter or Flood from the
         result (compare the stored port with in_port).
      W1 in the guide is find's loop and step 3 on a Vec of distinct u32 values.
      Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the lemma call
      inside assert forall: "assertion failed". Without the =~= before the push: "postcondition
      not satisfied" on the forall|k: u64| clause. In the lemma, without either =~= or without
      the recursive call: "postcondition not satisfied" on its ensures; without well_formed(t)
      in its requires, the same.
    */
    // BEGIN SPEC
    fn handle(&mut self, src: u64, dst: u64, in_port: u8) -> (r: Fwd)
        requires
            well_formed(old(self).macs@),
            src < 0x1_0000_0000_0000,
            dst < 0x1_0000_0000_0000,
        ensures
            well_formed(final(self).macs@),
            forall|k: u64|
                lookup(final(self).macs@, k) == if k == src { Some(in_port) } else { lookup(old(self).macs@, k) },
            match r {
                Fwd::Port(q) => lookup(final(self).macs@, dst) == Some(q) && q != in_port,
                Fwd::Filter => lookup(final(self).macs@, dst) == Some(in_port),
                Fwd::Flood => lookup(final(self).macs@, dst) is None,
            },
            r != Fwd::Port(in_port),
    // END SPEC
    {
        match find(&self.macs, src) {
            Some(i) => {
                proof {
                    assert forall|q: u64|
                        lookup(self.macs@.update(i as int, (src, in_port)), q)
                            == if q == src { Some(in_port) } else { lookup(self.macs@, q) } by {
                        lemma_learn(self.macs@, i as int, src, in_port, q);
                    }
                }
                self.macs.set(i, (src, in_port));
            },
            None => {
                // WHY: lookup unfolds the pushed table only through its drop_last.
                assert(self.macs@.push((src, in_port)).drop_last() =~= self.macs@);
                self.macs.push((src, in_port));
            },
        }
        match find(&self.macs, dst) {
            Some(j) => {
                let q = self.macs[j].1;
                if q == in_port {
                    Fwd::Filter
                } else {
                    Fwd::Port(q)
                }
            },
            None => Fwd::Flood,
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. find scans the table from the end, the way lookup recurses (R1; W1 has the loop). handle
    finds src, then sets in place with an induction lemma lifted to every MAC (R2, R3) or pushes
    (R4, R5), then finds dst in the updated table.
H2. find: invariant i <= t.len(); lookup(t@, k) equals lookup on t@.subrange(0, i); no key k at
    or after i (R1); =~= before the loop (subrange(0, len) is t@) and in the body (drop_last of
    subrange(0, i) is subrange(0, i - 1)). Lemma, decreases t.len(): if i < t.len() - 1, update
    and drop_last commute, then recurse; else the update's drop_last is t.drop_last() (R2). Push
    branch: the pushed table's drop_last is the old table (R4).
H3. find: assert(t@.subrange(0, i as int) =~= t@); while i > 0
        invariant i <= t.len(), lookup(t@, k) == lookup(t@.subrange(0, i as int), k),
            forall|j: int| i <= j < t.len() ==> t[j].0 != k,
        decreases i,
      { assert(t@.subrange(0, i as int).drop_last() =~= t@.subrange(0, i - 1)); … }
    proof fn lemma_learn(t: Seq<(u64, u8)>, i: int, k: u64, p: u8, q: u64)
      requires well_formed(t), 0 <= i < t.len(), t[i].0 == k,
      ensures lookup(t.update(i, (k, p)), q) == if q == k { Some(p) } else { lookup(t, q) },
      decreases t.len(),
      { if i < t.len() - 1 { assert(t.update(i, (k, p)).drop_last() =~= t.drop_last().update(i, (k, p)));
            lemma_learn(t.drop_last(), i, k, p, q); }
        else { assert(t.update(i, (k, p)).drop_last() =~= t.drop_last()); } }
    handle, found at i: proof { assert forall|q: u64| lookup(self.macs@.update(i as int, (src, in_port)), q)
        == if q == src { Some(in_port) } else { lookup(self.macs@, q) } by { lemma_learn(…); } }
      not found: assert(self.macs@.push((src, in_port)).drop_last() =~= self.macs@); then push.
*/
