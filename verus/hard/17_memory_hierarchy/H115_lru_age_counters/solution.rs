// H115 | Age-counter LRU refines the recency list | 30-60 min | abstraction function with choose, exists witnesses in assert forall, injectivity pins a chosen value, two-state lemma with *old(self), &mut Vec loop with old/new invariant, search loop with early return, Seq::remove, milestones
// GOAL
//   One set of a W-way set-associative cache (W = ages.len(), 2 <= W <= 16) keeps true LRU order
//   the way hardware does, with one age counter per way: ages[v] (a u8) is the number of ways used
//   more recently than way v. So age 0 is the most recently used way (MRU) and age W - 1 the least
//   recently used one (LRU). No list is stored: the recency list is a function of the counters.
//   holder(k) is the way whose age is k (picked with choose), and view() is the list holder(0),
//   holder(1), ..., holder(W - 1), MRU first, as in M206's recency list with the ways as keys.
//   well_formed(): the ages are a permutation of 0..W-1, stated as three clauses: every age is
//   below W, no two ways share an age, and every age k < W has a holder. (The third follows from
//   the first two by counting; it is stated so that no counting argument is needed.)
//   Notation: seq![w] + s is w followed by s, s.remove(i) is s without its entry i, s.last() is
//   its last entry, and s.drop_last() is s without its last entry. With s the list before the call:
//     access(w)  way w is used (a hit). With p = ages[w], every way younger than w (age < p) ages
//                by one and w becomes 0. The list becomes seq![w] + s.remove(p): w moves to the
//                front, as in M206's hit case.
//     victim()   returns the LRU way, s.last(), found by scanning for the age W - 1.
//     miss()     a miss in the full set: the LRU way is evicted, refilled and used. It returns
//                s.last(), and the list becomes seq![s.last()] + s.drop_last() (M206's full miss).
//
// GUIDE
//   Entries R1–R8 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   access's SKELETON also covers the two MILESTONEs above it, age_all and lemma_every_age_held.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct AgeLru {
    pub ages: Vec<u8>,
}

impl AgeLru {
    pub open spec fn holder(&self, k: int) -> usize {
        choose|v: usize| v < self.ages.len() && self.ages[v as int] == k
    }

    pub open spec fn view(&self) -> Seq<usize> {
        Seq::new(self.ages.len() as nat, |k: int| self.holder(k))
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& 2 <= self.ages.len() <= 16
        &&& forall|v: int| 0 <= v < self.ages.len() ==> #[trigger] self.ages[v] < self.ages.len()
        &&& forall|v: int, u: int|
                0 <= v < self.ages.len() && 0 <= u < self.ages.len()
                && #[trigger] self.ages[v] == #[trigger] self.ages[u] ==> v == u
        &&& forall|k: int| 0 <= k < self.ages.len() ==>
                #[trigger] self.holder(k) < self.ages.len() && self.ages[self.holder(k) as int] == k
    }
}
// END SPEC

// The new age of a way whose age was a, when the way with age p is used.
pub open spec fn bump(a: u8, p: u8) -> u8 {
    if a == p { 0 } else if a < p { (a + 1) as u8 } else { a }
}

// MILESTONE (optional: change or delete)
// Every age a becomes bump(a, p): one compare-and-increment per way.
fn age_all(ages: &mut Vec<u8>, p: u8)
    ensures
        final(ages).len() == old(ages).len(),
        forall|v: int| 0 <= v < final(ages).len() ==> #[trigger] final(ages)[v] == bump(old(ages)[v], p),
{
    let n = ages.len();
    for i in 0..n
        invariant
            ages.len() == n,
            forall|v: int| 0 <= v < i ==> #[trigger] ages[v] == bump(old(ages)[v], p),
            forall|v: int| i <= v < n ==> #[trigger] ages[v] == old(ages)[v],
    {
        let a = ages[i];
        if a == p {
            ages.set(i, 0);
        } else if a < p {
            // WHY: no overflow, since a < p <= 255.
            ages.set(i, a + 1);
        }
    }
}

// MILESTONE (optional: change or delete)
// s is the set before access(w), t after it: t's ages are s's, bumped. Every age of t has a holder.
proof fn lemma_every_age_held(s: AgeLru, t: AgeLru, w: usize)
    requires
        s.well_formed(),
        w < s.ages.len(),
        t.ages.len() == s.ages.len(),
        forall|v: int| 0 <= v < t.ages.len() ==> #[trigger] t.ages[v] == bump(s.ages[v], s.ages[w as int]),
    ensures
        forall|k: int| 0 <= k < t.ages.len() ==>
            #[trigger] t.holder(k) < t.ages.len() && t.ages[t.holder(k) as int] == k,
{
    let p = s.ages[w as int];
    assert forall|k: int| 0 <= k < t.ages.len() implies
        #[trigger] t.holder(k) < t.ages.len() && t.ages[t.holder(k) as int] == k by {
        // WHY: choose finds no witness by itself; the old holders are the witnesses.
        let u: usize = if k == 0 { w } else if k <= p { s.holder(k - 1) } else { s.holder(k) };
        assert(t.ages[u as int] == k);
    }
}

impl AgeLru {
    /* SKELETON · access
      The code is two lines. The work is the proof that the new ages are still a permutation;
      the two milestones above carry it. Write p for the old ages[w] and n for W.
      1. Milestone age_all: replace every age a by bump(a, p), one way at a time.        R4 R5
           loop:  for i in 0..n with n = ages.len(); read a = ages[i], set the new value
           invariants, written against old(ages):
             ages.len() == n                              set keeps the length; restate it    R4
             0 <= v < i:  ages[v] == bump(old(ages)[v], p)    done                            R4
             i <= v < n:  ages[v] == old(ages)[v]             untouched                       R4
           (each as forall|v: int| range ==> equation, with #[trigger] on ages[v]). The a + 1
           needs no bound of its own: it runs only when a < p, and p is a u8.                 R5
      2. Milestone lemma_every_age_held(s, t, w): s is the set before, t after. Its ensures is
         well_formed's "every age has a holder" clause for t. One assert forall over k (R2);
         inside it, name a witness u: usize for k, by cases on k. Each case but one is an OLD
         chosen way, s.holder(..) (R6):
             k == 0          the way that was just used
             1 <= k <= p     the way that held age k - 1 before (it aged by one)
             k > p           the way that held age k before (unchanged)
         then assert(t.ages[u as int] == k). That puts the witness in the context, so the
         chosen t.holder(k) holds age k too (R1).                                       R1 R2 R6
      3. access: read p, run age_all on self.ages with it, then call the lemma in a proof
         block. Its s is the set at entry, *old(self); its t is the set now, *self.            R6
      4. Nothing else. The other two well_formed clauses follow from bump by themselves: an
         age a < W stays below W, and bump is one-to-one (bump(a, p) == bump(b, p) only when
         a == b), so t's distinct-ages clause follows from s's. The list equation is checked
         entry by entry. By R7's index shift the right side's entry k is w for k == 0,
         s.holder(k - 1) for 1 <= k <= p and s.holder(k) for k > p: the witnesses of step 2,
         so a way whose new age is k. The left side's entry is t.holder(k), also of new age k,
         and the distinct-ages clause makes the two the same way (R3).                     R3 R7
         If your version fails there, these asserts, placed after the lemma call, state those
         facts one at a time; each verifies on the solution:
           assert(forall|a: u8, b: u8| #[trigger] bump(a, p) == #[trigger] bump(b, p) ==> a == b);
           assert(self.view()[0] == w);
           assert(forall|k: int| 1 <= k <= p ==>
               #[trigger] self.view()[k] == old(self).view()[k - 1]);
           assert(forall|k: int| p < k < self.ages.len() ==>
               #[trigger] self.view()[k] == old(self).view()[k]);
      Checkpoints (try them on a copy with tools/check-file <copy>). Without the lemma call:
      "postcondition not satisfied" on final(self).well_formed() (✘ on the holder clause) and on
      the list clause. In the lemma, without the inner assert: "assertion failed" on the assert
      forall statement (if you wrap it after implies, Verus points at the body line, with ✘ on
      both parts). With s.holder(k) as the witness for every k >= 1 (no k - 1 case): "assertion
      failed" at the inner assert. In age_all, without the "untouched" invariant: "invariant not
      satisfied at end of loop body" on the "done" one; without the length invariant:
      "precondition not satisfied" at ages[i] and at ages.set, and "postcondition not satisfied"
      on both of age_all's ensures, plus "recommendation not met" and "not all errors may have
      been reported" notes (see the cheatsheet's output table).
    */
// BEGIN SPEC
    fn access(&mut self, w: usize)
        requires
            old(self).well_formed(),
            w < old(self).ages.len(),
        ensures
            final(self).well_formed(),
            final(self).view() == seq![w] + old(self).view().remove(old(self).ages[w as int] as int),
// END SPEC
    {
        let p = self.ages[w];
        age_all(&mut self.ages, p);
        proof {
            lemma_every_age_held(*old(self), *self, w);
        }
    }

    /* SKELETON · victim
      1. n = self.ages.len(), then for i in 0..n, returning i as soon as
         self.ages[i] as usize == n - 1. The n - 1 needs no guard: inside the loop i < n, so
         n >= 1 (no well_formed needed for that).                                             R8
      2. Invariants. Inside the loop neither the requires nor n == self.ages.len() is known
         (loop isolation), so restate both, then say what the scan has ruled out:
           n == self.ages.len(), self.well_formed()       restated                             R8
           no way before i has age W - 1                  a forall over v in 0..i              R8
      3. The return inside the loop proves the ensures: the list's last entry holder(W - 1)
         has age W - 1, so has i, and the distinct-ages clause makes them equal (R3). After the
         loop, return 0: that line is unreachable, because holder(W - 1) has age W - 1 and the
         invariant at i == n says no way has.                                               R3 R8
      Checkpoints. Without the well_formed invariant: "postcondition not satisfied" on
      r == self.view().last() at the return inside the loop. Without the "no way before i"
      invariant: "postcondition not satisfied" on the same clause, at the return after the loop.
      Without n == self.ages.len(): the first of these, and "precondition not satisfied" at
      self.ages[i].
    */
// BEGIN SPEC
    fn victim(&self) -> (r: usize)
        requires
            self.well_formed(),
        ensures
            r == self.view().last(),
// END SPEC
    {
        let n = self.ages.len();
        for i in 0..n
            invariant
                n == self.ages.len(),
                self.well_formed(),
                forall|v: int| 0 <= v < i ==> #[trigger] self.ages[v] != n - 1,
        {
            if self.ages[i] as usize == n - 1 {
                return i;
            }
        }
        // WHY: unreachable: holder(n - 1) has age n - 1, and the invariant says no way has.
        0
    }

    /* SKELETON · miss
      1. r = self.victim(): r is the old list's last entry, so its age is W - 1.
      2. self.access(r): the list becomes seq![r] + s.remove(W - 1), and s.remove(W - 1) is
         s.drop_last() without a step (R7). Return r.                                         R7
      Checkpoints. Returning r without the access call: "postcondition not satisfied" on the
      list clause.
    */
// BEGIN SPEC
    fn miss(&mut self) -> (r: usize)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            r == old(self).view().last(),
            final(self).view() == seq![r] + old(self).view().drop_last(),
// END SPEC
    {
        let r = self.victim();
        self.access(r);
        r
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. access is age_all plus one lemma call (R4, R6). The only clause of well_formed that needs
    work is "every age has a holder": a chosen value needs a witness (R1), one per age k (R2).
    victim is a search loop (R8); miss is victim then access (R7).
H2. age_all's invariant splits the Vec at i: done (bump of the old value) and untouched, plus the
    length (R4). In lemma_every_age_held, the witness for k comes from the OLD state's holder
    (R6): age k is now held by the way that held k - 1 before (for 1 <= k <= p), by the way that
    held k (for k > p), and by w (for k == 0). victim's invariant restates well_formed and says
    "no way before i has age W - 1".
H3. The witness, inside lemma_every_age_held's assert forall over k (p = s.ages[w as int]):
        let u: usize = if k == 0 { w } else if k <= p { s.holder(k - 1) } else { s.holder(k) };
        assert(t.ages[u as int] == k);
    victim's scan invariant: forall|v: int| 0 <= v < i ==> #[trigger] self.ages[v] != n - 1
*/
