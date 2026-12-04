// M085 | Open-addressing lookup with linear probing | 10-15 min | open addressing, linear probing, wrap-around index, overflow bound, loop isolation, trigger by naming a term, exists witness
// GOAL
//   An open-addressing hash table t has cap = t.len() slots, each None (empty) or Some((key, value)).
//   Linear probing looks for key k at probe(k, d, cap) = (k % cap + d) % cap for the probe distance
//   d = 0, 1, …: the home slot h = k % cap, then onward, wrapping past slot cap - 1 to slot 0.
//   no_gaps(t): each stored key sits at a probe distance whose earlier probes are all occupied
//   (inserts without deletes keep this). Implement lookup: probe until the slot holds k (return
//   Some(value)), is empty, or d == cap (return None); None must mean k is in no slot. A full scan
//   also meets the spec but skips the point: why an empty slot ends the search. cap < usize::MAX / 2
//   keeps the exec sum h + d in range. has_key, present and reached are defined in the spec below.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 combines R1, R2 and R3 on a loop.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lookup
  1. cap = t.len(), and k's home slot h: usize. Compute it in u64, k % (cap as u64), and cast
     the result to usize: it is below cap, so the cast is exact. (R2's guide casts first; that is
     safe there only because its x is a u32.)                                              Traps
  2. One loop over the probe distance: d: usize from 0, while d < cap, with a decreases.
  3. Invariants. Inside the loop the `requires` and the values computed before it are not known
     (loop isolation), so restate:
       cap is t.len(), with the bound from `requires`       so (h + d) % cap cannot overflow  R1
       h is k's home slot, as a spec value (k as int % cap as int)                            R2
       no_gaps(t@)                                          the empty-slot exit needs it      R2
     and the search so far: no probe at a distance below d holds k. Write it with has_key and
     probe, and put #[trigger] on the probe term.                                              W1
  4. In the body, j = (h + d) % cap, then match t[j]:                                         R1
       None: return None. Before it, assert that j is the spec probe at distance d. That puts
         the term the no_gaps quantifier is waiting for into the context.                     R3
       Some(p) with p.0 == k: return Some(p.1). Before it, name slot j as the witness of the
         exists in the second postcondition.                                                  R4
       otherwise: d + 1. The search invariant at d is kept by itself.
  5. After the loop (d == cap): return None. Nothing to add: dk < cap = d is ruled out by the
     search invariant alone.
  Why an empty slot proves absence. If some slot jj held k, no_gaps gives a distance dk with
  probe dk == jj and every probe before dk occupied. dk < d contradicts the search invariant,
  dk == d the empty slot, and dk > d makes probe d occupied. After step 4's assert the verifier
  finds this case split by itself: no choose is needed.
  Optional extension (the verifier does not need it): write the argument out in the None arm, as
  `assert forall|jj: int| 0 <= jj < t.len() implies !has_key(t@, jj, k) by { … }`. Inside: if
  has_key(t@, jj, k), take dk with choose from reached, and split dk < d / dk > d, with one
  assert per case naming the probe that contradicts. It verifies (measured).
  Checkpoints (measured on the solution).
     Without the step 4 assert at the empty slot: "postcondition not satisfied" on
     `r is None ==> !present(t@, k)`, at the `return None` in the None arm.
     Without the witness assert: "postcondition not satisfied" on the `r is Some ==> exists …`
     clause, at `return Some(p.1)`.
     Without the restated no_gaps(t@): the same error as the empty-slot assert.
     Without the search invariant: "postcondition not satisfied" on `r is None ==> …`, at both
     None exits (in the None arm and after the loop).
     Without the restated home slot h: "possible arithmetic underflow/overflow" on
     `(h + d) % cap`, "invariant not satisfied at end of loop body" on the search invariant, and
     "assertion failed" on the step 4 assert at the empty slot.
     Without the restated bound: "possible arithmetic underflow/overflow" on `(h + d) % cap`.
*/
// BEGIN SPEC
// probe(k, d, cap): the slot that linear probing tries at distance d from k's home slot k % cap
spec fn probe(k: u64, d: int, cap: int) -> int {
    (k as int % cap + d) % cap
}

// slot j holds key k
spec fn has_key(t: Seq<Option<(u64, u64)>>, j: int, k: u64) -> bool {
    t[j] is Some && t[j].unwrap().0 == k
}

// some slot holds key k
spec fn present(t: Seq<Option<(u64, u64)>>, k: u64) -> bool {
    exists|j: int| 0 <= j < t.len() && #[trigger] has_key(t, j, k)
}

// slot j is k's probe at distance dk, and every probe before it is occupied
spec fn reached(t: Seq<Option<(u64, u64)>>, k: u64, j: int, dk: int) -> bool {
    &&& 0 <= dk < t.len()
    &&& probe(k, dk, t.len() as int) == j
    &&& forall|d: int| 0 <= d < dk ==> (#[trigger] t[probe(k, d, t.len() as int)]) is Some
}

// every stored key is reached from its home slot over occupied slots
spec fn no_gaps(t: Seq<Option<(u64, u64)>>) -> bool {
    forall|j: int, k: u64| 0 <= j < t.len() && #[trigger] has_key(t, j, k) ==>
        exists|dk: int| #[trigger] reached(t, k, j, dk)
}

fn lookup(t: &Vec<Option<(u64, u64)>>, k: u64) -> (r: Option<u64>)
    requires
        0 < t.len() < usize::MAX / 2,
        no_gaps(t@),
    ensures
        r is None ==> !present(t@, k),
        r is Some ==> exists|j: int| 0 <= j < t.len() && #[trigger] has_key(t@, j, k) && t@[j].unwrap().1 == r->0,
// END SPEC
{
    let cap = t.len();
    // WHY: k % cap in u64, then the cast: the result is below cap, so it fits a usize. A cast
    // k as usize first could cut off the high bits of k on a 32-bit usize.
    let h = (k % (cap as u64)) as usize;
    let mut d: usize = 0;
    while d < cap
        invariant
            cap == t.len(),
            0 < cap < usize::MAX / 2,
            h == k as int % cap as int,
            no_gaps(t@),
            forall|e: int| 0 <= e < d ==> !has_key(t@, #[trigger] probe(k, e, cap as int), k),
        decreases cap - d,
    {
        let j = (h + d) % cap;
        match t[j] {
            None => {
                // WHY: j is only an exec number. Naming it as probe d puts t@[probe(k, d, ..)] in
                // the context, so no_gaps' inner forall fires at d and rules out dk > d.
                assert(j == probe(k, d as int, cap as int));
                return None;
            },
            Some(p) => {
                if p.0 == k {
                    // WHY: the verifier does not search for the witness of an exists.
                    assert(has_key(t@, j as int, k));
                    return Some(p.1);
                }
            },
        }
        d = d + 1;
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A while loop over the probe distance d, as in W1: the slot is (h + d) % cap (R1), and the
    loop must be told again what h, cap and no_gaps are (R2). Two exits need one assert each:
    the empty slot (R3) and the found key (R4).
H2. The search invariant says that the probes at distances 0 .. d - 1 hold some other key or
    nothing: forall over e, has_key at probe(k, e, cap) is false. At the empty slot, assert that
    j equals probe(k, d as int, cap as int) (R3, as in W1). At the found key, assert has_key at j
    (R4).
H3. invariant cap == t.len(), 0 < cap < usize::MAX / 2, h == k as int % cap as int, no_gaps(t@),
        forall|e: int| 0 <= e < d ==> !has_key(t@, #[trigger] probe(k, e, cap as int), k),
    decreases cap - d
    None arm:   assert(j == probe(k, d as int, cap as int));
    found arm:  assert(has_key(t@, j as int, k));
*/
