// H050 | N threads, one counter | 1-1.5 h | learner-written atomic invariant, ghost contributions in a tracked Map, induction on a sum over a map, spawn loop with handle predicates, tracked maps built and emptied in loops
// GOAL
//   n threads, numbered 0 to n - 1, share a counter: an atomic u64 named count that starts at 0.
//   Each thread adds 1 to it once. Prove that after all of them are done the counter is n, for
//   every n. A thread cannot know the value of count, because the others may change it at any
//   moment, so the proof uses CONTRIBUTIONS. For each thread i a ghost variable holds what
//   that thread has added so far. Its authority half (GhostVarAuth<int>) is entry i of a ghost Map
//   g, which is stored together with the atomic. Its other half f (GhostVar<int>) belongs to
//   thread i, or to whoever is responsible for that thread. f@ is the value, f.id() names the
//   variable (a Loc, vstd's type for such names), and ids[i] is the id of thread i's variable.
//   A Map fs from thread numbers to halves is described by holds (which halves are in it), each_is
//   (all their values are x) and sum_frag (their sum).
//   You write
//     tally           what is always true of the value v of count and of the stored map g,
//     tally_is_total  what this says about count: v is the sum of the values of all n halves,
//     start           make the counter, n authorities and n halves,
//     inc             one thread's work: add 1 to count and to its own contribution,
//     spawn_all       start n threads; the i-th runs inc with half i and hands it back at the join,
//     read_total      whoever holds all n halves reads their sum from count,
//     sum_of_ones     n contributions of 1 make n.
//   count_to_n, the whole program, is given. Nothing states tally for you: it must be strong enough
//   for tally_is_total, start must establish it, and inc must keep it.
//   Memory model: sequentially consistent, and each atomic operation is one step. Safety only:
//   count_to_n returns None if a thread fails. Verus does not check which thread does the work, so
//   a spawn_all that calls inc before each spawn verifies too: do it inside the new thread.
//
// GUIDE
//   Entries R1–R9 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each hole below has a SKELETON: the order in which those entries are used. The two
//   MILESTONE helpers are optional.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::thread::{spawn, JoinHandle};

verus! {

// Given: what the contracts say about a map fs of halves. The two #![trigger …] terms make the
// forall in holds usable from a mention of fs[i] and from a mention of fs.contains_key(i) (R3).
// BEGIN SPEC
// fs has the half of every thread i with lo <= i < hi.
pub open spec fn holds(fs: Map<int, GhostVar<int>>, ids: Seq<Loc>, lo: int, hi: int) -> bool {
    forall|i: int| #![trigger fs[i]] #![trigger fs.contains_key(i)]
        lo <= i < hi ==> fs.contains_key(i) && fs[i].id() == ids[i]
}

// The halves of the threads i with lo <= i < hi all have the value x.
pub open spec fn each_is(fs: Map<int, GhostVar<int>>, lo: int, hi: int, x: int) -> bool {
    forall|i: int| lo <= i < hi ==> (#[trigger] fs[i])@ == x
}

// fs[0]@ + … + fs[n - 1]@
pub open spec fn sum_frag(fs: Map<int, GhostVar<int>>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { sum_frag(fs, n - 1) + fs[n - 1]@ }
}
// END SPEC

// The same sum over the stored authorities, for your tally. It is not part of the spec: change it
// if you like.
pub open spec fn sum_auth(g: Map<int, GhostVarAuth<int>>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { sum_auth(g, n - 1) + g[n - 1]@ }
}

/* SKELETON · tally
  The creative step. Each line is a question that a function below asks; its answer is a part.
  1. tally_is_total: what is v, in terms of the contributions in g?                        R4, R5
  2. inc and tally_is_total: inc changes the authority of thread i inside g, and both match an
     authority with a half. What must hold of entry i of g, for every thread i, so that this is
     allowed? A half brings its id with it: compare with the requires of inc.              R2, R6
  3. inc: why does v + 1 fit in a u64? inc knows its own contribution (0 before, 1 after), and of
     the others only what tally says.                                                          R7
  4. A forall over the entries of g needs both of the triggers that holds has.                 R3
  Write tally first, then tally_is_total. The errors for a wrong tally appear in the functions that
  use it.
  Checkpoints (try them on a copy with `tools/check-file <copy>`), with all other holes filled.
  Left as true: tally_is_total, tally_at_most_n and inc fail. With false: "invariant not satisfied
  before loop" on tally in start. Without 1: "postcondition not satisfied" on
  `v == sum_frag(*fs, n)` in tally_is_total and on `v <= n` in tally_at_most_n. Without the key in
  2: "precondition not satisfied" on the borrows of g's entry in tally_is_total and in inc. Without
  the id in 2: the same message, but on the whole expressions that match the entry with a half.
  Without 3: "postcondition not satisfied" on `v <= n` in tally_at_most_n. With `v <= n` in place
  of a limit on each contribution: "precondition not satisfied" on the recursive calls of
  tally_is_total and tally_at_most_n, and on the call of tally_at_most_n in inc, ✘ on `next <= …`.
  Without 4 the formula is right but not usable. With no trigger or only g[i]: errors in
  tally_is_total and tally_at_most_n; "invariant not satisfied at end of loop body" on tally in
  start; and in inc "precondition not satisfied" on the call of tally_at_most_n and "Cannot show
  invariant holds at end of block", ✘ on `g.dom().to_iset().contains(i)`. With only
  g.contains_key(i): errors in tally_is_total and tally_at_most_n, and in inc "precondition not
  satisfied" twice: on the whole expression that changes the authority together with its half (the
  borrow in it is fine, the ids are not known to be equal), and on the call of tally_at_most_n.
*/
// BEGIN SPEC
pub open spec fn tally(v: int, g: Map<int, GhostVarAuth<int>>, ids: Seq<Loc>, n: int) -> bool
// END SPEC
{
    &&& v == sum_auth(g, n)
    &&& forall|i: int| #![trigger g[i]] #![trigger g.contains_key(i)]
        0 <= i < n ==> g.contains_key(i) && g[i].id() == ids[i] && g[i]@ <= 1
}

/* SKELETON · tally_is_total
  It says what count means: v is the sum of the n halves. So it is 0 when all of them are 0, and n
  when all of them are 1. An induction that makes n smaller; there is nothing to do for n == 0.
  1. For n > 0, compare the last authority with its half.                                      R5
  2. A recursive call for the first n - 1. Ask: if tally holds of v, g and n, of which value does
     it hold with g and n - 1?                                                             R4, R5
  Checkpoints (on a copy, with tally filled in).
  Without step 1 or without step 2: "postcondition not satisfied" on `v == sum_frag(*fs, n)`. With
  the recursive call about v itself: the same error, and "precondition not satisfied" on the call,
  ✘ on `v == sum_auth(…)`.
*/
// BEGIN SPEC
proof fn tally_is_total(
    v: int,
    tracked g: &Map<int, GhostVarAuth<int>>,
    tracked fs: &Map<int, GhostVar<int>>,
    ids: Seq<Loc>,
    n: int,
)
    requires
        0 <= n,
        tally(v, *g, ids, n),
        holds(*fs, ids, 0, n),
    ensures
        v == sum_frag(*fs, n),
    decreases n,
// END SPEC
{
    if n > 0 {
        g.tracked_borrow(n - 1).agree(fs.tracked_borrow(n - 1));
        tally_is_total(v - g[n - 1]@, g, fs, ids, n - 1);
    }
}

// Given: the counter. n is the number of threads, and wf() says that tally holds at every moment.
// The macro is called by its full path, so that no macro of the same name defined elsewhere in
// this file can replace it.
// BEGIN SPEC
::vstd::prelude::struct_with_invariants!{
    pub struct Shared {
        pub count: AtomicU64<_, Map<int, GhostVarAuth<int>>, _>,
        pub ids: Ghost<Seq<Loc>>,
        pub n: u64,
    }

    pub open spec fn wf(&self) -> bool {
        predicate { self.ids@.len() == self.n }
        invariant on count with (ids, n) is (v: u64, g: Map<int, GhostVarAuth<int>>) {
            tally(v as int, g, ids@, n as int)
        }
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
// For inc and start. If h agrees with g on the entries 0 to n - 1, except perhaps at i, then their
// sums differ by the change at i. When i >= n nothing in the range changed. One induction covers
// both cases: for n > 0, a recursive call about the same g, h and i (R4).
// Checkpoint. Without the call: "postcondition not satisfied" on `sum_auth(h, n) == …`.
proof fn lemma_sum_update(
    g: Map<int, GhostVarAuth<int>>,
    h: Map<int, GhostVarAuth<int>>,
    i: int,
    n: int,
)
    requires
        0 <= i,
        forall|j: int| 0 <= j < n && j != i ==> h[j] == g[j],
    ensures
        sum_auth(h, n) == sum_auth(g, n) + (if i < n { h[i]@ - g[i]@ } else { 0 }),
    decreases n,
{
    if n > 0 {
        lemma_sum_update(g, h, i, n - 1);
    }
}

// MILESTONE (optional: change or delete)
// For inc. The count never exceeds the number of threads. The same induction as tally_is_total,
// without the halves (R4), and its recursive call is about the same value as there.
// Checkpoints. Without the call: "postcondition not satisfied" on `v <= n`. With the call about v
// itself: "precondition not satisfied" on it, ✘ on `v == sum_auth(…)`.
proof fn tally_at_most_n(v: int, g: Map<int, GhostVarAuth<int>>, ids: Seq<Loc>, n: int)
    requires
        0 <= n,
        tally(v, g, ids, n),
    ensures
        v <= n,
    decreases n,
{
    if n > 0 {
        // WHY: without its last entry, g sums to v minus that entry
        tally_at_most_n(v - g[n - 1]@, g, ids, n - 1);
    }
}

/* SKELETON · start
  1. Two empty tracked maps, one for the authorities and one for the halves, and an empty ghost
     Seq<Loc> for the ids.                                                                     W1
  2. A loop over i from 0 to n - 1. Its body is ghost: make a new pair of halves with value 0,
     push its id, insert the authority and the half at key i.                              R1, W1
  3. Its invariant: what the ensures and tally say, for the first i threads instead of all n. Use
     tally, holds and each_is themselves, with i for n. Add what tells you where the next id
     lands.                                                                                    W1
  4. The insert at key i must not change the sum over 0 to i - 1. The verifier does not see that:
     lemma_sum_update does, called with the map before and the map after the insert.           R4
  5. AtomicU64::new(Ghost(k), 0, Tracked(authorities)), where k is the pair of the two fields after
     `with` in the invariant, in that order and with their types: (Ghost(ids), n). Then the
     Shared, and the halves.                                                                   R9
  Checkpoints (on a copy, with tally filled in).
  Without the lemma call of step 4, or with the new map in both places: "invariant not satisfied at
  end of loop body" on tally. Without the length of ids in the invariant: the same error on tally
  and on holds, and "postcondition not satisfied" on r.0.wf(). Without the push of the id: on the
  length and on tally. Without tally in the invariant: "precondition not satisfied" on
  AtomicU64::new. Without holds or each_is: "postcondition not satisfied" on that clause.
*/
// BEGIN SPEC
fn start(n: u64) -> (r: (Shared, Tracked<Map<int, GhostVar<int>>>))
    ensures
        r.0.wf(),
        r.0.n == n,
        holds(r.1@, r.0.ids@, 0, n as int),
        each_is(r.1@, 0, n as int, 0),
// END SPEC
{
    let tracked mut auths: Map<int, GhostVarAuth<int>> = Map::tracked_empty();
    let tracked mut fs: Map<int, GhostVar<int>> = Map::tracked_empty();
    let ghost mut ids: Seq<Loc> = Seq::empty();
    for i in 0..n
        invariant
            ids.len() == i,
            tally(0, auths, ids, i as int),
            holds(fs, ids, 0, i as int),
            each_is(fs, 0, i as int, 0),
    {
        proof {
            let ghost before = auths;
            let tracked (a, f) = GhostVarAuth::<int>::new(0);
            ids = ids.push(a.id());
            auths.tracked_insert(i as int, a);
            fs.tracked_insert(i as int, f);
            // WHY: the new entry is outside 0..i, so the sum over 0..i is still 0
            lemma_sum_update(before, auths, i as int, i as int);
        }
    }
    let count = AtomicU64::new(Ghost((Ghost(ids), n)), 0, Tracked(auths));
    (Shared { count, ids: Ghost(ids), n }, Tracked(fs))
}

/* SKELETON · inc
  1. Rebind the half you were given, so that you may change it: let tracked mut mine = f;      R6
  2. One atomic_with_ghost! block around fetch_add(1) on c.count, with update prev -> next.    R6
  3. In its ghost block, keep a ghost copy of g, then move authority i and mine to 1.      R2, R6
  4. The sum grew by exactly 1: lemma_sum_update on the copy and the new g.                    R4
  5. next fits in a u64: tally_at_most_n, about next and the new g. It counts for fetch_add's own
     precondition, which is checked after the ghost block.                                     R7
     The lemmas of steps 4 and 5 are the two milestones above. You may call them before you have
     proved them; what to do there, and their checkpoints, are in the comments above them.
  6. Return the changed half: Tracked(mine).
  Checkpoints (on a copy, with tally and both milestones filled in).
  Without step 5, or with tally_at_most_n called on prev and the old g: "precondition not satisfied"
  on the atomic_with_ghost!, ✘ on `… + operand <= 18446744073709551615`. Without step 4, or with
  the copy taken after the change: "precondition not satisfied" on tally_at_most_n and "Cannot show
  invariant holds at end of block", ✘ on `next == sum_auth(…)`. With load() in place of
  fetch_add(1): the same two. With an empty ghost block: "postcondition not satisfied" on
  `out@@ == 1`, besides the errors about the invariant and the add.
*/
// BEGIN SPEC
fn inc(c: &Shared, i: u64, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)
    requires
        c.wf(),
        i < c.n,
        f.id() == c.ids@[i as int],
        f@ == 0,
    ensures
        out@.id() == f.id(),
        out@@ == 1,
// END SPEC
{
    let tracked mut mine = f;
    atomic_with_ghost!(&c.count => fetch_add(1); update prev -> next; ghost g => {
        let ghost before = g;
        g.tracked_borrow_mut(i as int).update(&mut mine, 1);
        lemma_sum_update(before, g, i as int, c.n as int);
        tally_at_most_n(next as int, g, c.ids@, c.n as int);
    });
    Tracked(mine)
}

/* SKELETON · spawn_all
  1. Rebind fs so that you may change it, and start with an empty Vec of handles.          R1, R8
  2. A loop over i from 0 to c.n - 1: take half i out of the map, clone the Arc, spawn a move
     closure that calls inc on both, push the handle.                                  R1, R8, W2
  3. Between the closure's result type and its body, its ensures: what thread i promises about the
     half it hands back. In the body use the clone, not c, which the thread may not borrow.    R8
  4. The invariant has three roles: which halves are still in the map, with which value (holds and
     each_is over a range that shrinks from the left); how many handles there are; and what every
     handle so far promises (the forall of the ensures, for j < i). Restate c.wf().            R8
  Checkpoints (on a copy).
  Without step 3: "invariant not satisfied at end of loop body" on the forall about the handles;
  the same when only the id is missing there. With step 3 but the body Tracked(f): "unable to prove
  post-condition of closure" on `t@@ == 1`. Without the forall in the invariant: "postcondition not
  satisfied" on the second ensures. Without the number of handles: the first error again, and
  "postcondition not satisfied" on hs.len() == c.n. Without c.wf(), holds or each_is:
  "precondition not satisfied" on inc in the closure (without holds also on tracked_remove). With
  holds and each_is from 0 instead of i: "invariant not satisfied at end of loop body" on both.
*/
// BEGIN SPEC
fn spawn_all(c: &Arc<Shared>, Tracked(fs): Tracked<Map<int, GhostVar<int>>>) -> (hs: Vec<
    JoinHandle<Tracked<GhostVar<int>>>,
>)
    requires
        c.wf(),
        holds(fs, c.ids@, 0, c.n as int),
        each_is(fs, 0, c.n as int, 0),
    ensures
        hs.len() == c.n,
        forall|j: int, t: Tracked<GhostVar<int>>|
            0 <= j < c.n && #[trigger] hs[j].predicate(t) ==> t@.id() == c.ids@[j] && t@@ == 1,
// END SPEC
{
    let tracked mut rest = fs;
    let mut hs: Vec<JoinHandle<Tracked<GhostVar<int>>>> = Vec::new();
    for i in 0..c.n
        invariant
            c.wf(),
            hs.len() == i,
            holds(rest, c.ids@, i as int, c.n as int),
            each_is(rest, i as int, c.n as int, 0),
            forall|j: int, t: Tracked<GhostVar<int>>|
                0 <= j < i && #[trigger] hs[j].predicate(t) ==> t@.id() == c.ids@[j] && t@@ == 1,
    {
        let tracked f = rest.tracked_remove(i as int);
        let d = c.clone();
        hs.push(
            spawn(
                move || -> (t: Tracked<GhostVar<int>>)
                    ensures
                        t@.id() == d.ids@[i as int],
                        t@@ == 1,
                { inc(&d, i, Tracked(f)) },
            ),
        );
    }
    hs
}

/* SKELETON · read_total
  1. One atomic_with_ghost! block around a load of c.count, with returning r.                  W3
  2. In the ghost block, one call that compares every authority with its half: tally_is_total. It
     wants a shared borrow of g: &g.                                                       R5, W3
  Checkpoints (on a copy).
  Without step 2: "postcondition not satisfied" on `r == sum_frag(*fs, c.n as int)`. Returning c.n:
  the same.
*/
// BEGIN SPEC
fn read_total(c: &Shared, Tracked(fs): Tracked<&Map<int, GhostVar<int>>>) -> (r: u64)
    requires
        c.wf(),
        holds(*fs, c.ids@, 0, c.n as int),
    ensures
        r == sum_frag(*fs, c.n as int),
// END SPEC
{
    atomic_with_ghost!(&c.count => load(); returning r; ghost g => {
        tally_is_total(r as int, &g, fs, c.ids@, c.n as int);
    })
}

/* SKELETON · sum_of_ones
  1. sum_frag peels off the last entry, so this is an induction on n: for n > 0, one recursive
     call. The empty sum is 0 by definition.                                                   R4
  Checkpoint. Without the recursive call: "postcondition not satisfied" on `sum_frag(fs, n) == n`.
*/
// BEGIN SPEC
proof fn sum_of_ones(fs: Map<int, GhostVar<int>>, n: int)
    requires
        0 <= n,
        each_is(fs, 0, n, 1),
    ensures
        sum_frag(fs, n) == n,
    decreases n,
// END SPEC
{
    if n > 0 {
        sum_of_ones(fs, n - 1);
    }
}

// Given: the whole program. It joins the threads from the last to the first and collects their
// halves in done. After the loop done holds all n of them, each with the value 1, so the count is
// n. None means that a thread failed: its half is lost, and nothing is known about the count.
// BEGIN SPEC
fn count_to_n(n: u64) -> (r: Option<u64>)
    ensures
        r matches Some(v) ==> v == n,
{
    let (shared, Tracked(fs)) = start(n);
    let c = Arc::new(shared);
    let mut hs = spawn_all(&c, Tracked(fs));
    let tracked mut done: Map<int, GhostVar<int>> = Map::tracked_empty();
    let mut j = n;
    while j > 0
        invariant
            j <= n,
            c.n == n,
            hs.len() == j,
            forall|k: int, t: Tracked<GhostVar<int>>|
                0 <= k < j && #[trigger] hs[k].predicate(t) ==> t@.id() == c.ids@[k] && t@@ == 1,
            holds(done, c.ids@, j as int, n as int),
            each_is(done, j as int, n as int, 1),
        decreases j,
    {
        j = j - 1;
        match hs.pop().unwrap().join() {
            Ok(t) => {
                let Tracked(f) = t;
                proof { done.tracked_insert(j as int, f); }
            },
            Err(_) => return None,
        }
    }
    let r = read_total(&c, Tracked(&done));
    proof { sum_of_ones(done, n as int); }
    Some(r)
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A thread knows its own contribution exactly, and the others only through tally. So tally says
    what the count is (a sum over g) and one thing about each entry of g by itself; limiting only
    the total does not survive an induction or an inc. The sums are recursive, so every fact about
    them for a general n is a short induction (R4, R5).
H2. tally: v is sum_auth(g, n), and for every i below n: g has the key i, the id is ids[i], the
    value is at most 1 (with the two triggers of R3). tally_is_total, both milestones and
    sum_of_ones each have the body `if n > 0 { … }` with one recursive call at n - 1. For the two
    about tally, the count without the last thread is v - g[n - 1]@. tally_is_total also compares
    the last authority with its half (R5). start is W1 with a second map, then R9. inc: one
    fetch_add; change entry i in place (R2, R6), then lemma_sum_update, then tally_at_most_n (R7).
    spawn_all is W2 in the loop of R8, with a map that gets smaller (R1). read_total is W3.
H3. tally:        &&& v == sum_auth(g, n)
                  &&& forall|i: int| #![trigger g[i]] #![trigger g.contains_key(i)]
                        0 <= i < n ==> g.contains_key(i) && g[i].id() == ids[i] && g[i]@ <= 1
    tally_is_total, for n > 0:  g.tracked_borrow(n - 1).agree(fs.tracked_borrow(n - 1));
                                tally_is_total(v - g[n - 1]@, g, fs, ids, n - 1);
    start:        invariant ids.len() == i, tally(0, auths, ids, i as int),
                    holds(fs, ids, 0, i as int), each_is(fs, 0, i as int, 0),
                  and after the inserts: lemma_sum_update(before, auths, i as int, i as int);
    inc:          let ghost before = g;
                  g.tracked_borrow_mut(i as int).update(&mut mine, 1);
                  lemma_sum_update(before, g, i as int, c.n as int);
                  tally_at_most_n(next as int, g, c.ids@, c.n as int);
    spawn_all:    invariant c.wf(), hs.len() == i, holds(rest, c.ids@, i as int, c.n as int),
                    each_is(rest, i as int, c.n as int, 0), and the forall of the ensures for j < i;
                  closure: ensures t@.id() == d.ids@[i as int], t@@ == 1, where d = c.clone()
    read_total:   tally_is_total(r as int, &g, fs, c.ids@, c.n as int);
*/
