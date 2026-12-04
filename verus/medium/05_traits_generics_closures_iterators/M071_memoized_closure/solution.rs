// M071 | Memoize a closure | 10-15 min | closure in a struct field, (self.f)(x), struct predicate over f.ensures, &mut self with old/final, loop over a &mut parameter, cache as a witness of consistency
// GOAL
//   Memo<F> holds a closure f from u64 to u64 and a cache: one slot per argument 0..n-1, each None
//   (not computed yet) or Some(v). wf() says that f may be called on every u64 and that every
//   Some(v) in slot i is a result f may return on i: f.ensures((i,), v), where (i,) is the
//   one-element argument tuple. Write new(f, n), which makes n empty slots, and get(i): on a
//   filled slot return its value; otherwise call f once on i, store the result in slot i and
//   return it. Then write lookups(m, qs): answer every query qs[k] (each below the cache length)
//   through m.get, so that every answer is a result of f on its query and equal queries get equal
//   answers. f.ensures is a relation, so two calls of f on the same argument need not agree: only
//   the cache makes them agree. Calling m.f directly for each query fails that last ensures. The
//   frozen client() memoizes such a relational closure (ensures y <= x, body x / 2) and checks it.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods and the function below each have a SKELETON: the order in which those
//   entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Memo<F: Fn(u64) -> u64> {
    f: F,
    cache: Vec<Option<u64>>,
}
// END SPEC

impl<F: Fn(u64) -> u64> Memo<F> {
    /* SKELETON · new
      1. Return the struct literal Memo { f, cache: … } with n slots, all None. `vec![None; n]`
         is exactly that (length n, every entry None); a push loop also works.
      2. Nothing to add: the literal gives m.f == f, so new's requires about f is the first half
         of wf(), and the second half holds because no slot is Some.                            R1
      Checkpoints. With the stub's empty cache: "postcondition not satisfied" on
      `m.cache.len() == n` and on the all-None clause.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool {
        &&& forall|x: u64| self.f.requires((x,))
        &&& forall|j: int|
            0 <= j < self.cache.len() && self.cache[j] is Some ==> self.f.ensures(
                (j as u64,),
                self.cache[j]->Some_0,
            )
    }

    fn new(f: F, n: usize) -> (m: Self)
        requires
            forall|x: u64| f.requires((x,)),
        ensures
            m.wf(),
            m.f == f,
            m.cache.len() == n,
            forall|j: int| 0 <= j < n ==> m.cache[j] is None,
    // END SPEC
    {
        Memo { f, cache: vec![None; n] }
    }

    /* SKELETON · get
      1. Match on the slot: match self.cache[i] { Some(v) => …, None => … }.
      2. Some(v): return v. The last ensures pins this arm and only this one (R5). wf() says v is
         a result of f on i (R3). The cache is unchanged, and the verifier sees by itself that
         this is the update of slot i with the value it already holds.                          R3, R5
      3. None: call the stored closure on i. Write (self.f)(i as u64), with the parentheses (R2);
         wf() gives the call's requires. Store the result with self.cache.set(i, Some(…)) and
         return it.                                                                            R2, R4
      4. Nothing else: the new wf() comes by itself, slot i from the call's ensures and every
         other slot from wf() at entry (R4's probe). W1 is the same shape on the guide's Tab.   W1
      Checkpoints. Without the set: "postcondition not satisfied" on
      `final(self).cache@ == old(self).cache@.update(i as int, Some(r))`. Calling f again on a
      filled slot (and storing and returning that): "postcondition not satisfied" on the last
      ensures, `old(self).cache[i as int] matches Some(v) ==> r == v`.
    */
    // BEGIN SPEC
    fn get(&mut self, i: usize) -> (r: u64)
        requires
            self.wf(),
            i < self.cache.len(),
        ensures
            final(self).wf(),
            final(self).f == old(self).f,
            old(self).f.ensures((i as u64,), r),
            final(self).cache@ == old(self).cache@.update(i as int, Some(r)),
            old(self).cache[i as int] matches Some(v) ==> r == v,
    // END SPEC
    {
        match self.cache[i] {
            Some(v) => v,
            None => {
                let v = (self.f)(i as u64);
                self.cache.set(i, Some(v));
                v
            },
        }
    }
}

/* SKELETON · lookups
  1. An empty output Vec and one loop, for k in 0..qs.len(). Body: let r = m.get(qs[k]); then push
     r.
  2. Invariants. The loop changes the &mut parameter m through get, so only the invariant
     describes m inside the loop and at the return, and the requires is not known in it (R6):
       every qs[j] < old(m).cache.len()      restated from requires                            R6
       m.wf()                                get's first requires                              R6
       m.cache.len() == old(m).cache.len()   with the bound, get's second requires             R6
       m.f == old(m).f                       get's ensures speak of the current m.f            R6
       out.len() == k
       every answer so far sits in its query's slot: the cache entry at qs[j] is Some of
       out[j], for j < k; work out the formula                                                 R7
  3. Nothing else. Both answer clauses follow from the tie: m.wf() says what a cached value is
     (R3), and equal queries read the same slot. The tie is kept by get's ensures: the update
     touches slot qs[k] only, and on a hit get returns the stored value (R5).
  Checkpoints. Without the tie: "postcondition not satisfied" on both answer clauses (the f.ensures
  one and the last one, ✘ `out.view().index(j) == out.view().index(k)`). Without m.wf():
  "precondition not satisfied" at m.get(qs[k]), pointing at `self.wf()`, and "postcondition not
  satisfied" on the f.ensures clause. Without m.f == old(m).f: "postcondition not satisfied" on the
  f.ensures clause. Without the restated bound: "precondition not satisfied" at m.get(qs[k]),
  pointing at `i < self.cache.len()`, and "invariant not satisfied at end of loop body" on the tie;
  without the length, the same two and also the f.ensures postcondition. Calling
  (m.f)(qs[k] as u64) instead of get, with an invariant `m.f.ensures((qs[j] as u64,), out[j])` in
  place of the tie: "postcondition not satisfied" on the last ensures only.
*/
// BEGIN SPEC
fn lookups<F: Fn(u64) -> u64>(m: &mut Memo<F>, qs: &Vec<usize>) -> (out: Vec<u64>)
    requires
        m.wf(),
        forall|k: int| 0 <= k < qs.len() ==> qs[k] < m.cache.len(),
    ensures
        out.len() == qs.len(),
        forall|k: int| 0 <= k < qs.len() ==> old(m).f.ensures((qs[k] as u64,), out[k]),
        forall|j: int, k: int|
            0 <= j < qs.len() && 0 <= k < qs.len() && qs[j] == qs[k] ==> out[j] == out[k],
// END SPEC
{
    let mut out: Vec<u64> = Vec::new();
    for k in 0..qs.len()
        invariant
            forall|j: int| 0 <= j < qs.len() ==> qs[j] < old(m).cache.len(),
            m.wf(),  // WHY: get changes m, so the loop forgets everything about m not stated here
            m.cache.len() == old(m).cache.len(),
            m.f == old(m).f,  // WHY: get's ensures speak of m.f; the postcondition speaks of old(m).f
            out.len() == k,
            forall|j: int| 0 <= j < k ==> m.cache[qs[j] as int] == Some(out[j]),  // WHY: the cache is the witness: equal queries read one slot
    {
        let r = m.get(qs[k]);
        out.push(r);
    }
    out
}

// BEGIN SPEC
fn client() {
    let half = |x: u64| -> (y: u64)
        ensures
            y <= x,
    {
        x / 2
    };
    let mut m = Memo::new(half, 10);
    let qs: Vec<usize> = vec![4, 7, 4];
    let out = lookups(&mut m, &qs);
    assert(out[0] <= 4);
    assert(out[0] == out[2]);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. new is one struct literal (R1). get matches on the slot: return a cached value (R3, R5), or
    call the stored closure (R2), store the result with set and return it (R4, W1). lookups calls
    m.get once per query in a loop over the &mut parameter (R6), whose invariant ties every answer
    to its query's cache slot (R7).
H2. get needs no assert: wf() gives the call's requires and the meaning of a cached value, and
    the verifier re-proves wf() after the set. In lookups the loop changes m, so the invariant
    carries m.wf(), m.f == old(m).f, the cache length and the restated qs bound (R6). The answers
    need one more invariant and no assert: the slot at qs[j] holds Some(out[j]). wf() then says
    out[j] is a result of f, and equal queries read the same slot.
H3. invariant:  forall|j: int| 0 <= j < qs.len() ==> qs[j] < old(m).cache.len(),  m.wf(),
                m.cache.len() == old(m).cache.len(),  m.f == old(m).f,  out.len() == k,
                forall|j: int| 0 <= j < k ==> m.cache[qs[j] as int] == Some(out[j]),
    get's None arm: let v = (self.f)(i as u64); self.cache.set(i, Some(v)); v
*/
