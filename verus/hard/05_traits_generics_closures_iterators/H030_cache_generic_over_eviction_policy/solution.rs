// H030 | Cache safe under any eviction policy | 45-75 min | generic struct over a trait, Ghost pattern parameters, &mut calls on a field, abstract spec fns in a generic contract, exists witnesses, assert forall with choose, early-return search loops, argmin loop, trait impls with a ghost capacity, milestones
// GOAL
//   A Cache<P> keeps (key, value) pairs of u64 in slots, a Vec<Option<(u64, u64)>> (None = an
//   empty slot), and asks its eviction policy pol: P which slot to overwrite when all are full.
//   P is any type that implements the frozen trait Policy. A policy's state is seen only through
//   three spec fns with no body: wf(cap) (ready for cap slots), may_evict(slot) (its rule allows
//   evicting that slot now) and recent(slot) (that slot counts as just used). touch(slot, ..)
//   makes a slot recent; victim(..) returns a slot below cap that may_evict allowed in the state
//   before the call. cap is a Ghost<nat> parameter: a spec value the caller passes as Ghost(e),
//   which exec code cannot read.
//   For a sequence of slots s: held(s, p) = some slot is Some(p); key_at(s, i, k) = slot i holds
//   a pair with key k; has_key(s, k) = some slot does; full(s) = no slot is None;
//   keys_unique(s) = no two slots hold the same key. A Cache is wf when it has a slot, its keys
//   are unique, and pol.wf(number of slots) holds.
//   Write get(k): the value held for k, touching its slot, or None when no slot has key k; no
//   slot changes. Write put(k, v): afterwards (k, v) is held in a recent slot, in place of k's old
//   pair; every other old pair stays, except one returned as evicted, and only when the cache was
//   full without k; that pair sat in a slot the policy's may_evict allowed. get and put are proved
//   once, for every P, from Policy's contracts alone. Then implement Policy for Fifo (victims in
//   turn: next is the next victim, n the number of slots) and for LruStamps (stamps[i] is the
//   clock at slot i's last touch; every stamp is below the clock, and a recent slot's stamp is
//   above every other, until the clock saturates at u64::MAX, where both are dropped; a victim
//   has a smallest stamp); their spec fns are frozen. The spec cannot force every behaviour: a
//   Fifo victim that always returns the same slot, an LRU touch that jumps the clock straight to
//   u64::MAX, and a put that also calls victim on a hit (it moves the policy on without an
//   eviction) all verify, and none of them is FIFO or LRU. The frozen client builds one cache
//   of each kind.
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   get, put and the two impls each have a SKELETON: the order in which those entries are used.
//   The three MILESTONE helpers are optional: change them or delete them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait Policy {
    spec fn wf(&self, cap: nat) -> bool;

    spec fn may_evict(&self, slot: int) -> bool;

    spec fn recent(&self, slot: int) -> bool;

    fn touch(&mut self, slot: usize, Ghost(cap): Ghost<nat>)
        requires
            self.wf(cap),
            slot < cap,
        ensures
            final(self).wf(cap),
            final(self).recent(slot as int),
    ;

    fn victim(&mut self, Ghost(cap): Ghost<nat>) -> (s: usize)
        requires
            self.wf(cap),
            cap > 0,
        ensures
            s < cap,
            old(self).may_evict(s as int),
            final(self).wf(cap),
    ;
}

spec fn held(s: Seq<Option<(u64, u64)>>, p: (u64, u64)) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == Some(p)
}

spec fn key_at(s: Seq<Option<(u64, u64)>>, i: int, k: u64) -> bool {
    0 <= i < s.len() && s[i] is Some && (s[i]->0).0 == k
}

spec fn has_key(s: Seq<Option<(u64, u64)>>, k: u64) -> bool {
    exists|i: int| #![trigger s[i]] key_at(s, i, k)
}

spec fn full(s: Seq<Option<(u64, u64)>>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] is Some
}

spec fn keys_unique(s: Seq<Option<(u64, u64)>>) -> bool {
    forall|i: int, j: int|
        0 <= i < s.len() && 0 <= j < s.len() && i != j && s[i] is Some && s[j] is Some
            ==> (s[i]->0).0 != (s[j]->0).0
}

struct Cache<P: Policy> {
    slots: Vec<Option<(u64, u64)>>,
    pol: P,
}

struct Fifo {
    next: usize,
    n: usize,
}

struct LruStamps {
    stamps: Vec<u64>,
    clock: u64,
}
// END SPEC

impl<P: Policy> Cache<P> {
    // BEGIN SPEC
    spec fn wf(&self) -> bool {
        &&& self.slots.len() > 0
        &&& keys_unique(self.slots@)
        &&& self.pol.wf(self.slots.len() as nat)
    }
    // END SPEC

    // MILESTONE (optional: change or delete)
    // The slot holding key k, if any.
    fn find_slot(&self, k: u64) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> key_at(self.slots@, i as int, k),
            r is None ==> !has_key(self.slots@, k),
    {
        for i in 0..self.slots.len()
            invariant
                forall|j: int| 0 <= j < i ==> !key_at(self.slots@, j, k),
        {
            if let Some(p) = self.slots[i] {
                if p.0 == k {
                    return Some(i);
                }
            }
        }
        None
    }

    // MILESTONE (optional: change or delete)
    // An empty slot, if any.
    fn free_slot(&self) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.slots.len() && self.slots@[i as int] is None,
            r is None ==> full(self.slots@),
    {
        for i in 0..self.slots.len()
            invariant
                forall|j: int| 0 <= j < i ==> self.slots@[j] is Some,
        {
            if self.slots[i].is_none() {
                return Some(i);
            }
        }
        None
    }

    /* SKELETON · get
      get and put are verified once, for an unknown P: pol's wf, may_evict and recent have no
      body here, and the only facts about pol are the ensures of the Policy calls you make.     R1
      0. Milestone find_slot (above): scan the slots with `for i in 0..self.slots.len()`, return
         Some(i) at the first slot whose pair has key k, and None after the loop. Its invariant
         is what the None case needs: no slot before i has key k.                               R3
      1. Match find_slot(k). None: return None (find_slot's None clause is get's).              W1
      2. Some(i): touch slot i through the field, self.pol.touch(i, Ghost(..)), with the number
         of slots as the ghost cap (the cap that wf is about). The slots are unchanged by the
         call, by itself.                                                               R1, R2, W1
      3. Return the value of the pair in slot i (unwrap is safe: key_at says slot i is Some).
      Checkpoints. Without the touch: "postcondition not satisfied" on
      `forall|i: int| key_at(old(self).slots@, i, k) ==> final(self).pol.recent(i)`, with ✘
      `(mut_ref_future(old(self))).pol.recent(i)` in the tree. find_slot without its invariant:
      "postcondition not satisfied" on `r is None ==> !has_key(self.slots@, k)`.
    */
    // BEGIN SPEC
    fn get(&mut self, k: u64) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            final(self).wf(),
            final(self).slots@ == old(self).slots@,
            r matches Some(v) ==> held(old(self).slots@, (k, v)),
            r is None ==> !has_key(old(self).slots@, k),
            forall|i: int| key_at(old(self).slots@, i, k) ==> final(self).pol.recent(i),
    // END SPEC
    {
        match self.find_slot(k) {
            Some(i) => {
                self.pol.touch(i, Ghost(self.slots.len() as nat));
                Some(self.slots[i].unwrap().1)
            },
            None => None,
        }
    }

    /* SKELETON · put
      0. Milestone free_slot (above): the same scan as find_slot, for a None slot; None after the
         loop must mean full. Work out its invariant.                                           R3
      1. Choose the slot i: find_slot(k) when k is there; else free_slot(); else the policy's
         self.pol.victim(Ghost(n)), n the number of slots (cap > 0 comes from wf). victim's
         ensures give i < n, and may_evict(i) for pol as it was: the witness for the last
         ensures.                                                                           R1, R2
      2. A ghost snapshot of the slots, and the old pair read from slot i; set slot i to
         Some((k, v)); touch slot i. Unique keys after the set come by themselves: every other
         slot's key differs from k (by keys_unique if found, else by !has_key).                 W2
      3. Two proof steps:                                                                       W2
           a witness for held(final, (k, v)): the slot you set                                  R4
           every old pair with another key, other than slot i's old pair, is still held: an
           assert forall over p, with choose for p's old slot, and a witness there              R5
         "Every final pair is (k, v) or old" and the evicted clauses then come by themselves.
      4. Return slot i's old pair if it was Some with a key other than k, else None.
      Checkpoints. Without the touch: "postcondition not satisfied" on
      `forall|i: int| key_at(final(self).slots@, i, k) ==> final(self).pol.recent(i)`. Without
      the witness: the same on `held(final(self).slots@, (k, v))`. Without the assert forall:
      the same on the clause `forall|p: (u64, u64)| held(old(self).slots@, p) && …`, with ✘
      `held((mut_ref_future(old(self))).slots.view(), p)`; without only the witness inside it:
      "assertion failed" on its `implies` line. Skipping free_slot (find, then victim): the
      same postcondition error on `full(old(self).slots@)`. Skipping find_slot: the same on
      `final(self).wf()` (✘ keys_unique) and on the recent clause. Slot 0 instead of victim:
      the same on the last ensures (✘ the exists with may_evict).
    */
    // BEGIN SPEC
    fn put(&mut self, k: u64, v: u64) -> (evicted: Option<(u64, u64)>)
        requires
            self.wf(),
        ensures
            final(self).wf(),
            final(self).slots.len() == old(self).slots.len(),
            held(final(self).slots@, (k, v)),
            forall|i: int| key_at(final(self).slots@, i, k) ==> final(self).pol.recent(i),
            forall|p: (u64, u64)| held(final(self).slots@, p)
                ==> p == (k, v) || (held(old(self).slots@, p) && p.0 != k),
            forall|p: (u64, u64)| held(old(self).slots@, p) && p.0 != k && evicted != Some(p)
                ==> held(final(self).slots@, p),
            evicted is Some ==> !has_key(old(self).slots@, k) && full(old(self).slots@),
            evicted matches Some(p) ==> p.0 != k && !held(final(self).slots@, p)
                && exists|i: int| 0 <= i < old(self).slots.len() && old(self).slots@[i] == Some(p)
                    && old(self).pol.may_evict(i),
    // END SPEC
    {
        let n = self.slots.len();
        let i = match self.find_slot(k) {
            Some(i) => i,
            None => match self.free_slot() {
                Some(i) => i,
                None => self.pol.victim(Ghost(n as nat)),
            },
        };
        let ghost s0 = self.slots@;
        let old_pair = self.slots[i];
        self.slots.set(i, Some((k, v)));
        self.pol.touch(i, Ghost(n as nat));
        assert(self.slots@[i as int] == Some((k, v)));  // WHY: the witness for held(.., (k, v))
        assert forall|p: (u64, u64)| held(s0, p) && p.0 != k && old_pair != Some(p)
            implies held(self.slots@, p) by {
            let j = choose|j: int| 0 <= j < s0.len() && s0[j] == Some(p);
            assert(self.slots@[j] == Some(p));  // WHY: j != i, so set left slot j alone
        }
        match old_pair {
            Some(p) => if p.0 == k {
                None
            } else {
                Some(p)
            },
            None => None,
        }
    }
}

// MILESTONE (optional: change or delete)
// The index of a smallest element of v.
fn argmin(v: &Vec<u64>) -> (m: usize)
    requires
        v.len() > 0,
    ensures
        m < v.len(),
        forall|j: int| 0 <= j < v.len() ==> v[m as int] <= v[j],
{
    let mut m: usize = 0;
    for i in 1..v.len()
        invariant
            m < i,
            forall|j: int| 0 <= j < i ==> v[m as int] <= v[j],
    {
        if v[i] < v[m] {
            m = i;
        }
    }
    m
}

/* SKELETON · Fifo's touch and victim
  Each fn proves Policy's ensures with Fifo's spec fns (their bodies are known inside the impl).
  cap cannot be read in exec code; wf says n == cap, so read self.n instead.                    R6
  1. touch: nothing to do, since recent is true for every slot (FIFO ignores hits): keep {}.
  2. victim: return next (that is may_evict), and advance next by one, wrapping to 0 after the
     last slot, so that next < n still holds.
  Checkpoints. Returning 0 (the stub): "postcondition not satisfied", pointing at
  `old(self).may_evict(s as int)` in the trait. With an unconditional
  `self.next = self.next + 1`: the same at `final(self).wf(cap)` in the trait.
*/
impl Policy for Fifo {
    // BEGIN SPEC
    spec fn wf(&self, cap: nat) -> bool {
        self.n == cap && self.next < self.n
    }

    spec fn may_evict(&self, slot: int) -> bool {
        slot == self.next
    }

    spec fn recent(&self, slot: int) -> bool {
        true
    }
    // END SPEC

    fn touch(&mut self, slot: usize, Ghost(cap): Ghost<nat>) {
    }

    fn victim(&mut self, Ghost(cap): Ghost<nat>) -> (s: usize) {
        let s = self.next;
        if self.next + 1 < self.n {
            self.next = self.next + 1;
        } else {
            self.next = 0;
        }
        s
    }
}

/* SKELETON · LruStamps's touch and victim
  wf ties cap to stamps.len(), and keeps every stamp below the clock (until it saturates).      R6
  1. touch: stamp the slot with the clock (stamps.set), then advance the clock unless it is
     u64::MAX. recent(slot) then holds: the slot's stamp is the old clock, above every other
     stamp; and every stamp is below the new clock.                                             R7
  2. victim: return argmin(&self.stamps). Milestone argmin (above): a best index m from 0 and
     `for i in 1..v.len()`, with two invariants: m stays in range, and v[m] is at most every
     element scanned so far.                                                                    R8
  Checkpoints. touch without the set: "postcondition not satisfied" at
  `final(self).recent(slot as int)` in the trait. Without the increment: the same at
  `final(self).wf(cap)` in the trait (the new stamp is not below the clock). Without the
  guard on the clock: "possible arithmetic underflow/overflow" on `self.clock + 1`, with ✘
  `(mut_ref_current(self)).clock + 1 < 18446744073709551616`. victim returning 0 (the stub): the
  same postcondition error at `old(self).may_evict(s as int)` in the trait. argmin without
  `m < i`: "postcondition not satisfied" on `m < v.len()`, and "precondition not satisfied"
  at v[m] in the body; without the other invariant: the same postcondition error on its
  forall ensures.
*/
impl Policy for LruStamps {
    // BEGIN SPEC
    spec fn wf(&self, cap: nat) -> bool {
        &&& self.stamps.len() == cap
        &&& self.clock == u64::MAX
            || forall|j: int| 0 <= j < self.stamps.len() ==> self.stamps[j] < self.clock
    }

    spec fn may_evict(&self, slot: int) -> bool {
        forall|j: int| 0 <= j < self.stamps.len() ==> self.stamps[slot] <= self.stamps[j]
    }

    spec fn recent(&self, slot: int) -> bool {
        self.clock == u64::MAX
            || forall|j: int| 0 <= j < self.stamps.len() && j != slot
                ==> self.stamps[j] < self.stamps[slot]
    }
    // END SPEC

    fn touch(&mut self, slot: usize, Ghost(cap): Ghost<nat>) {
        self.stamps.set(slot, self.clock);
        if self.clock < u64::MAX {
            self.clock = self.clock + 1;
        }
    }

    fn victim(&mut self, Ghost(cap): Ghost<nat>) -> (s: usize) {
        argmin(&self.stamps)
    }
}

// BEGIN SPEC
fn client() {
    let mut c = Cache { slots: vec![None, None], pol: Fifo { next: 0, n: 2 } };
    assert(c.slots@[1] is None);
    let e = c.put(7, 70);
    assert(e is None);
    let r = c.get(7);
    assert(r == Some(70u64));
    let mut d = Cache { slots: vec![Some((1, 10))], pol: LruStamps { stamps: vec![0], clock: 1 } };
    assert(held(d.slots@, (1u64, 10u64)));
    let e = d.put(2, 20);
    assert(e == Some((1u64, 10u64)));
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. get and put know pol only through Policy's ensures (R1): find the slot (find_slot, R3), call
    the policy through the field with the slot count as Ghost cap (R2), and prove the exists
    clauses with witnesses (R4, R5); W1 has get's shape and W2 put's proof shape. Fifo and
    LruStamps are short impls (R6): LRU's touch is a guarded clock (R7) and its victim the argmin
    loop (R8).
H2. put: i = find_slot(k), else free_slot(), else self.pol.victim(Ghost(n)). Snapshot the slots,
    set slot i, touch it; assert the witness for (k, v) at slot i; then "old pairs with another
    key are still held" as an assert forall that chooses p's old slot j (j != i, since slot i's
    old pair is excluded) and asserts the new slot j. Invariants: find_slot, no slot before i
    has key k; free_slot, every slot before i is Some; argmin, m < i and v[m] <= every scanned
    v[j]. Fifo: return next and wrap; LRU touch: set the stamp, then the guarded increment.
H3. assert(self.slots@[i as int] == Some((k, v)));
    assert forall|p: (u64, u64)| held(s0, p) && p.0 != k && old_pair != Some(p)
        implies held(self.slots@, p) by {
        let j = choose|j: int| 0 <= j < s0.len() && s0[j] == Some(p);
        assert(self.slots@[j] == Some(p));
    }
    find_slot:  invariant forall|j: int| 0 <= j < i ==> !key_at(self.slots@, j, k),
    argmin:     invariant m < i, forall|j: int| 0 <= j < i ==> v[m as int] <= v[j],
*/
