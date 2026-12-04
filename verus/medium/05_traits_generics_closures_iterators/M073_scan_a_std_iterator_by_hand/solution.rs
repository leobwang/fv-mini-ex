// M073 | Drive a std iterator by hand | 10-15 min | std Iterator driven by next(), prophetic remaining(), obeys_prophetic_iter_laws, decreases decrease()->Some_0, loop with return, (*final(it)) in ensures, v.iter() bridge
// GOAL
//   take_below(it, k) drives a std iterator it by hand. It calls it.next() until an item is at
//   least k or it runs out, and returns n, the number of items below k before the stop. vstd
//   describes it by it.remaining(), the sequence of items it will still return. remaining() is
//   prophetic (a spec value about the future): fine in specs, rejected in a decreases. The
//   iterator obeys the laws (it.obeys_prophetic_iter_laws(): next() returns what remaining()
//   predicts), and it.decrease() is Some(d), a plain measure that every Some from next() makes
//   smaller. The stopper (the first item >= k) is consumed too, so afterwards it yields exactly
//   the items after the stopper. In an ensures, (*final(it)) is the iterator at the return.
//   Then write stop_and_next(v, k): run take_below on v.iter(), call next() once more, and
//   return n with the item after the stopper (None if there is none). An index loop over v also
//   verifies stop_and_next, and teaches nothing.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

/* SKELETON · take_below
  1. A counter n: usize from 0, and one `loop` (no `while` guard: the stop comes from next()).
     Body: match it.next() { Some(x) => …, None => … }. In the Some arm *x is the item, and the
     verifier knows by itself that it is old(it).remaining()[n] (from the "what is left"
     invariant and next's ensures).                                                            R1
  2. Some(x): if *x >= k, return n (the stopper is already consumed); otherwise n = n + 1.
     None: return n.
  3. decreases it.decrease()->Some_0, the measure next() makes smaller.                        R2
  4. Invariants. The loop changes it, so only the invariant describes it:
       the laws still hold                    it.obeys_prophetic_iter_laws()                   R2
       the measure is still Some              it.decrease() is Some                            R2
       the length bound, restated             for n + 1 (requires are not known in a loop)
       n <= the old length                    so the subrange below makes sense
       what is left: old(it).remaining() without its first n items, as a subrange            R3
       every item scanned so far is below k   work this one out: it is an ensures at n
  5. Nothing else: at each return the ensures follow from the invariants and next's ensures,
     the consumption clause included. No assert is needed.
  Checkpoints. Without the laws invariant, or without "what is left": "postcondition not
  satisfied" on the stopper ensures `*old(it).remaining()[n as int] >= k` and on the
  consumption ensures (✘ `(mut_ref_future(old(it))).remaining() =~= …`, the tree's name for
  (*final(it))), and "possible arithmetic underflow/overflow" on n = n + 1. Without the laws,
  the tree also marks the run-out clause (✘ `(mut_ref_future(old(it))).remaining().len() == 0`).
  Without `it.decrease() is Some`: "decreases not satisfied at end of loop", at the `loop`.
  Without the restated bound: the overflow on n = n + 1 alone. Without n <= the old length:
  "postcondition not satisfied" on `n <= old(it).remaining().len()`. Without the "below k"
  invariant: the same on `forall|j: int| 0 <= j < n ==> *old(it).remaining()[j] < k`.
*/
// BEGIN SPEC
fn take_below<'a, I: Iterator<Item = &'a u64>>(it: &mut I, k: u64) -> (n: usize)
    requires
        old(it).obeys_prophetic_iter_laws(),
        old(it).decrease() is Some,
        old(it).remaining().len() <= usize::MAX,
    ensures
        n <= old(it).remaining().len(),
        forall|j: int| 0 <= j < n ==> *old(it).remaining()[j] < k,
        n < old(it).remaining().len() ==> *old(it).remaining()[n as int] >= k,
        n < old(it).remaining().len() ==> (*final(it)).remaining() == old(it).remaining().subrange(
            n + 1,
            old(it).remaining().len() as int,
        ),
        n == old(it).remaining().len() ==> (*final(it)).remaining().len() == 0,
// END SPEC
{
    let mut n: usize = 0;
    loop
        invariant
            it.obeys_prophetic_iter_laws(),
            it.decrease() is Some,  // WHY: next() keeps the measure Some only if it is Some now
            old(it).remaining().len() <= usize::MAX,
            n <= old(it).remaining().len(),
            it.remaining() == old(it).remaining().subrange(n as int, old(it).remaining().len() as int),
            forall|j: int| 0 <= j < n ==> *old(it).remaining()[j] < k,
        decreases it.decrease()->Some_0,  // WHY: remaining() is prophetic, rejected here
    {
        match it.next() {
            Some(x) => {
                if *x >= k {
                    return n;
                }
                n = n + 1;
            },
            None => {
                return n;
            },
        }
    }
}

/* SKELETON · stop_and_next
  1. let mut it = v.iter(). Its remaining() is v's items as references (&v[j]), its laws hold
     and its measure is Some, so take_below's requires come by themselves, even without the
     bridge (the cheatsheet's R4 shows a callee whose length requires does need it).
  2. The bridge: assert that every v[j] is *it.remaining()[j]. take_below's facts are about
     old(it).remaining()[j], and the ensures here are about v[j]; the assert connects them.    R4
  3. let n = take_below(&mut it, k); then match it.next() once more, with *x for the item. The
     consumption clause says what that next() returns, by itself. Return (n, that item).        R1
  Checkpoints. Without the bridge: "postcondition not satisfied" on
  `forall|j: int| 0 <= j < r.0 ==> v[j] < k`. Without the second next() (returning None):
  "postcondition not satisfied" on the r.1 ensures.
*/
// BEGIN SPEC
fn stop_and_next(v: &Vec<u64>, k: u64) -> (r: (usize, Option<u64>))
    ensures
        r.0 <= v.len(),
        forall|j: int| 0 <= j < r.0 ==> v[j] < k,
        r.0 < v.len() ==> v[r.0 as int] >= k,
        r.1 == (if r.0 + 1 < v.len() { Some(v[r.0 + 1]) } else { None::<u64> }),
// END SPEC
{
    let mut it = v.iter();
    assert(forall|j: int| 0 <= j < v.len() ==> v[j] == *it.remaining()[j]);  // WHY: take_below speaks of remaining()[j], the ensures of v[j]
    let n = take_below(&mut it, k);
    let next = match it.next() {
        Some(x) => Some(*x),
        None => None,
    };
    (n, next)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. take_below has W1's loop shape (a `loop` around `match it.next()` with a counter, R1–R3), but
    no maximum, and a return at the stopper as well as at None. stop_and_next is v.iter(), one
    assert (R4), the call, and one more next().
H2. The invariant must carry everything about it that the ensures need: the laws and
    `decrease() is Some` (R2), the restated length bound for n + 1, n <= the old length, what is
    left as a subrange of old(it).remaining() (R3), and that the first n old items are below k.
    decreases it.decrease()->Some_0 (R2).
H3. invariant:  it.obeys_prophetic_iter_laws(), it.decrease() is Some,
                old(it).remaining().len() <= usize::MAX, n <= old(it).remaining().len(),
                it.remaining() == old(it).remaining().subrange(n as int, old(it).remaining().len() as int),
                forall|j: int| 0 <= j < n ==> *old(it).remaining()[j] < k,
    bridge:     assert(forall|j: int| 0 <= j < v.len() ==> v[j] == *it.remaining()[j]);
*/
