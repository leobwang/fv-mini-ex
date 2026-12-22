// M102 | Two threads, one counter, ghost contributions | 15-20 min | auxiliary (contribution) ghost variables, inductive atomic invariant, fetch_add with update, agree with two authorities, Arc shared with spawn
// GOAL
//   Two threads, A and B, share a counter, an atomic u64 named count that starts at 0. Each adds 1
//   to it once. Prove that after both are done the counter is 2. No thread can know the value of
//   count, because the other one may change it at any moment. So the proof uses CONTRIBUTIONS:
//   for each thread a ghost variable holding what that thread has added so far. Its authority half
//   (GhostVarAuth<int>) is stored with the atomic, a in g.0 for thread A and b in g.1 for thread B.
//   Its other half, f (GhostVar<int>), belongs to the thread. f@ is the value, and f.id() names the
//   variable (a Loc, vstd's type for such names). A result such as out is a half inside a Tracked
//   wrapper, so it takes one more @: out@ is the half, out@.id() its id and out@@ its value.
//   wf() ties count and the two authorities together at every moment: the authorities have the ids
//   ida and idb, and tally(v, a, b) holds for the value v of count.
//   Write tally: it must imply v == a + b (count_is_sum), and be strong enough for inc. Then write
//   inc (add 1 to count and to your own contribution), spawn_inc (run inc on a new thread that
//   shares the counter through an Arc, a shared pointer) and read_total (whoever holds both halves
//   knows the count exactly). start and count_to_two are given.
//   Memory model: sequentially consistent, and each atomic operation is one step. Safety only:
//   count_to_two returns None if the thread fails. Verus does not check which thread does the work,
//   so calling inc before the spawn verifies too: do it inside the new thread.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::thread::{spawn, JoinHandle};

verus! {

/* SKELETON · tally
  1. Say what the value v is, in terms of the two contributions a and b (count_is_sum).        R2
  2. inc must be able to use tally before its add and prove it again after, whatever the other
     thread has done so far. Ask what inc knows: its own contribution is 0 before and 1 after,
     and about the other one only what tally says. So limit each contribution separately.      R2
  The errors for a wrong tally appear in the functions below that use it.
  Checkpoints (try them on a copy with `tools/check-file <copy>`), with the other holes filled.
  Without step 2, or with a limit on only one contribution: "precondition not satisfied" on the
  atomic_with_ghost! of inc, with ✘ on `… + operand <= 18446744073709551615` (the add may
  overflow). With v <= 2 in place of step 2: "Cannot show invariant holds at end of block" there.
  Without step 1: "postcondition not satisfied" on `v == a + b` in count_is_sum and on
  `r == fa@ + fb@` in read_total, and the precondition error in inc. With false: "precondition
  not satisfied" on AtomicU64::new in start.
*/
// BEGIN SPEC
pub open spec fn tally(v: int, a: int, b: int) -> bool
// END SPEC
{
    &&& v == a + b
    &&& a <= 1
    &&& b <= 1
}

// Given: count_is_sum says what the count means, and must follow from your tally by itself. start
// makes the counter and the two threads' halves, and needs tally(0, 0, 0).
// The macro is called by its full path, so that no macro of the same name defined elsewhere in
// this file can replace it.
// BEGIN SPEC
proof fn count_is_sum(v: int, a: int, b: int)
    requires
        tally(v, a, b),
    ensures
        v == a + b,
{
}

::vstd::prelude::struct_with_invariants!{
    pub struct Shared {
        pub count: AtomicU64<_, (GhostVarAuth<int>, GhostVarAuth<int>), _>,
        pub ida: Ghost<Loc>,
        pub idb: Ghost<Loc>,
    }

    pub open spec fn wf(&self) -> bool {
        invariant on count with (ida, idb) is (v: u64, g: (GhostVarAuth<int>, GhostVarAuth<int>)) {
            &&& g.0.id() == ida@
            &&& g.1.id() == idb@
            &&& tally(v as int, g.0@, g.1@)
        }
    }
}

impl Shared {
    // The id of thread A's contribution (is_a) or of thread B's (!is_a).
    pub open spec fn id_of(&self, is_a: bool) -> Loc {
        if is_a { self.ida@ } else { self.idb@ }
    }
}

fn start() -> (r: (Shared, Tracked<GhostVar<int>>, Tracked<GhostVar<int>>))
    ensures
        r.0.wf(),
        r.1@.id() == r.0.id_of(true),
        r.2@.id() == r.0.id_of(false),
        r.1@@ == 0,
        r.2@@ == 0,
{
    let tracked (ga, fa) = GhostVarAuth::<int>::new(0);
    let tracked (gb, fb) = GhostVarAuth::<int>::new(0);
    let ghost ida = ga.id();
    let ghost idb = gb.id();
    let count = AtomicU64::new(Ghost((Ghost(ida), Ghost(idb))), 0, Tracked((ga, gb)));
    (Shared { count, ida: Ghost(ida), idb: Ghost(idb) }, Tracked(fa), Tracked(fb))
}
// END SPEC

/* SKELETON · inc
  1. Rebind the half you were given, so that it can change: let tracked mut mine = f;          R3
  2. One atomic_with_ghost! block around fetch_add(1) on c.count.                              R3
  3. In its ghost block, move your own contribution to 1. Which of g.0 and g.1 it is depends on
     is_a, and an ordinary `if` works in a ghost block. Leave the other authority alone.   R1, R3
  4. Return the changed half: Tracked(mine).                                                   R3
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 3: "Cannot show invariant holds at end of block", and "postcondition not
  satisfied" on `out@@ == 1`. With g.0 in both cases: "precondition not satisfied" on the update
  (wrong id). With load() in place of fetch_add(1): the first error alone. With a load() block
  and then a store(v + 1) block that has step 3: the first error alone, on the store (the other
  thread may have added in between, and its add would be lost).
  The first error does not say which part of tally fails. To see it, name the new value with
  `update prev -> next;` and assert tally of it at the end of the ghost block (R3).
*/
// BEGIN SPEC
fn inc(c: &Shared, is_a: bool, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)
    requires
        c.wf(),
        f.id() == c.id_of(is_a),
        f@ == 0,
    ensures
        out@.id() == f.id(),
        out@@ == 1,
// END SPEC
{
    let tracked mut mine = f;
    atomic_with_ghost!(&c.count => fetch_add(1); ghost g => {
        if is_a {
            g.0.update(&mut mine, 1);
        } else {
            g.1.update(&mut mine, 1);
        }
    });
    Tracked(mine)
}

/* SKELETON · spawn_inc
  1. Keep the one spawn call and its `move` closure. The closure takes over c and f, and what
     the requires say about them is known inside it.                                           R4
  2. Its body is one call of inc. inc wants a &Shared, and &c is accepted: c is an Arc.    R4, W1
  3. Between the closure's result type and its body, add an ensures: what the thread promises
     about the half it hands back.                                                             W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 3: "postcondition not satisfied" on the forall … h.predicate(t) clause, with ✘ on
  both parts in the tree. With step 3 but the stub's body: "unable to prove post-condition of
  closure" on `t@@ == 1`. Without `move`: E0597 "does not live long enough", on `c` and on `is_a`.
*/
// BEGIN SPEC
fn spawn_inc(c: Arc<Shared>, is_a: bool, Tracked(f): Tracked<GhostVar<int>>) -> (h: JoinHandle<
    Tracked<GhostVar<int>>,
>)
    requires
        c.wf(),
        f.id() == c.id_of(is_a),
        f@ == 0,
    ensures
        forall|t: Tracked<GhostVar<int>>| #[trigger]
            h.predicate(t) ==> t@.id() == f.id() && t@@ == 1,
// END SPEC
{
    spawn(
        move || -> (t: Tracked<GhostVar<int>>)
            ensures
                t@.id() == f.id(),
                t@@ == 1,
        { inc(&c, is_a, Tracked(f)) },
    )
}

/* SKELETON · read_total
  1. One atomic_with_ghost! block around a load of c.count; its value is the result.           R1
  2. In the ghost block, tie each authority to the half that belongs to it. Then tally speaks
     about fa@ and fb@.                                                                    R1, W2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 2, or with only one of the two authorities: "postcondition not satisfied" on
  `r == fa@ + fb@`. With fa and fb exchanged: "precondition not satisfied" on both calls.
*/
// BEGIN SPEC
fn read_total(
    c: &Shared,
    Tracked(fa): Tracked<&GhostVar<int>>,
    Tracked(fb): Tracked<&GhostVar<int>>,
) -> (r: u64)
    requires
        c.wf(),
        fa.id() == c.id_of(true),
        fb.id() == c.id_of(false),
    ensures
        r == fa@ + fb@,
// END SPEC
{
    atomic_with_ghost!(&c.count => load(); ghost g => {
        g.0.agree(fa);
        g.1.agree(fb);
    })
}

// Given: the whole program. Thread B is the new one, and this thread is A. After the join this
// thread holds both halves, each with value 1. None means that the thread failed: then its half is
// lost, and nothing is known about the count.
// BEGIN SPEC
fn count_to_two() -> (r: Option<u64>)
    ensures
        r matches Some(v) ==> v == 2,
{
    let (shared, Tracked(fa), Tracked(fb)) = start();
    let c = Arc::new(shared);
    let h = spawn_inc(c.clone(), false, Tracked(fb));
    let Tracked(fa) = inc(&c, true, Tracked(fa));
    match h.join() {
        Ok(t) => {
            let Tracked(fb) = t;
            Some(read_total(&c, Tracked(&fa), Tracked(&fb)))
        },
        Err(_) => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A thread knows its own contribution exactly, and the other one only through tally (R1). So
    tally must say enough about each contribution for the other thread's add to be safe (R2).
H2. tally: the value is the sum, and neither contribution is above 1 (R2). inc: fetch_add(1), and
    in its ghost block update your own authority together with mine (R3). spawn_inc: a closure
    that calls inc and promises the same two things as inc (R4, W1). read_total: a load, and two
    agrees in the ghost block (W2).
H3. tally:      &&& v == a + b   &&& a <= 1   &&& b <= 1
    inc:        atomic_with_ghost!(&c.count => fetch_add(1); ghost g => {
                    if is_a { g.0.update(&mut mine, 1); } else { g.1.update(&mut mine, 1); } });
    spawn_inc:  ensures t@.id() == f.id(), t@@ == 1,   body: { inc(&c, is_a, Tracked(f)) }
    read_total: the same macro with load(), and g.0.agree(fa); g.1.agree(fb); as the ghost block
*/
