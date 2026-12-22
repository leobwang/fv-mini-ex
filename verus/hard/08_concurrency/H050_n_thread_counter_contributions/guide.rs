/* Guide for H050 (N threads, one counter).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H050_n_thread_counter_contributions/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H050` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums of contributions).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec, spec fn, proof fn), and one
ghost variable, one thread and one atomic at a time: E073 (agree, update), E074 (spawn, join),
E076 (atomic_with_ghost!, struct_with_invariants!).
*/
use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::thread::{spawn, JoinHandle};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// evens(m, n) = how many of the values m[0], …, m[n - 1] are even. It peels off the LAST key.
pub open spec fn evens(m: Map<int, int>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { evens(m, n - 1) + if m[n - 1] % 2 == 0 { 1int } else { 0int } }
}

// twice(k) = 2 + … + 2 (k times), so 2 * k. But the verifier unfolds it only one level.
pub open spec fn twice(k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { twice(k - 1) + 2 }
}

proof fn lemma_twice(k: int)
    requires
        0 <= k,
    ensures
        twice(k) == 2 * k,
    decreases k,
{
    if k > 0 {
        lemma_twice(k - 1);
    }
}

// Peak: a shared u64 named top, and n players. The authority of player i's ghost variable (its
// best score so far) is entry i of a tracked Map that is stored with the atomic. Every authority
// has the id ids[i], and no player's best is above top.
struct_with_invariants!{
    pub struct Peak {
        pub top: AtomicU64<_, Map<int, GhostVarAuth<int>>, _>,
        pub ids: Ghost<Seq<Loc>>,
        pub n: u32,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on top with (ids, n) is (v: u64, g: Map<int, GhostVarAuth<int>>) {
            forall|i: int| #![trigger g[i]] #![trigger g.contains_key(i)]
                0 <= i < n ==> {
                    &&& g.contains_key(i)
                    &&& g[i].id() == ids@[i]
                    &&& g[i]@ <= v
                }
        }
    }
}

// Pairs: a shared u64 named w that holds twice(k), where k <= 10 is the value of a ghost variable.
struct_with_invariants!{
    pub struct Pairs {
        pub w: AtomicU64<_, GhostVarAuth<int>, _>,
        pub id: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on w with (id) is (v: u64, g: GhostVarAuth<int>) {
            &&& g.id() == id@
            &&& 0 <= g@ <= 10
            &&& v == twice(g@)
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `m.tracked_insert(i, x);` and `m.tracked_remove(i)` on a tracked Map change the CONTEXT. A
// tracked Map holds resources, here halves of ghost variables: insert moves x in under the key i,
// remove moves the entry out and adds the GOAL m.contains_key(i). All other entries stay as they
// were. The key is an int.
proof fn r1_move(
    tracked a: &mut Map<int, GhostVar<int>>,
    tracked b: &mut Map<int, GhostVar<int>>,
    i: int,
)
    requires
        old(a).contains_key(i),
    ensures
        final(b).contains_key(i),
        final(b)[i] == old(a)[i],
        !final(a).contains_key(i),
{
    b.tracked_insert(i, a.tracked_remove(i));  // ◀ R1
    // ? let tracked again = a.tracked_remove(i);
    // ? assert(forall|j: int| j != i && old(a).contains_key(j) ==> a.contains_key(j) && a[j] == old(a)[j]);
}

// R2 · `m.tracked_borrow_mut(i)` lends out entry i for a change in place: GOAL m.contains_key(i),
// and afterwards the CONTEXT has m == the old m with only entry i replaced. Together with
// `update(f, 9)` (GOAL: equal ids) both halves of variable i become 9. To compare m with what it was
// inside a longer function, name the old map first: `let ghost before = m;`.
proof fn r2_in_place(
    tracked m: &mut Map<int, GhostVarAuth<int>>,
    tracked f: &mut GhostVar<int>,
    i: int,
)
    requires
        old(m).contains_key(i),
        old(m)[i].id() == old(f).id(),
    ensures
        final(m)[i]@ == 9,
        final(f)@ == 9,
        forall|j: int| j != i ==> final(m)[j] == old(m)[j],
{
    m.tracked_borrow_mut(i).update(f, 9);  // ◀ R2
    // ? assert(*m == old(m).insert(i, m[i]));
    // ? assert(m[i].id() == old(m)[i].id());
}

// R3 · a TRIGGER decides when the verifier uses a forall: only when a term of that shape is
// mentioned. A forall over the entries of a map says two things, "the key is there" and "the entry
// is such and such". With the trigger m.contains_key(i) alone, mentioning m[0] does not use it; an
// assert that mentions the key does.
proof fn r3_one_trigger(m: Map<int, int>, n: int)
    requires
        0 < n,
        forall|i: int| 0 <= i < n ==> #[trigger] m.contains_key(i) && m[i] <= 5,
    ensures
        m[0] <= 5,
{
    // ? assert(m[0] < 6);
    assert(m.contains_key(0));  // ◀ R3
}

// With both triggers, a mention of either term uses the forall, and no assert is needed.
proof fn r3_two_triggers(m: Map<int, int>, n: int)
    requires
        1 < n,
        forall|i: int| #![trigger m[i]] #![trigger m.contains_key(i)]
            0 <= i < n ==> m.contains_key(i) && m[i] <= 5,
{
    // ? assert(m[0] <= 5);
    // ? assert(m.contains_key(1));
}

// R4 · evens is recursive, and the verifier unfolds it one level. So a fact about evens(m, n) for a
// general n needs induction: a proof fn that calls itself at n - 1. The call puts the statement for
// n - 1 into the CONTEXT, and one unfolding does the rest. The second lemma is of the kind "a
// change outside the range 0..n does not matter", which is not obvious to the verifier either.
proof fn r4_bound(m: Map<int, int>, n: int)
    requires
        0 <= n,
    ensures
        evens(m, n) <= n,
    decreases n,
{
    if n > 0 {
        r4_bound(m, n - 1);  // ◀ R4
    }
}

proof fn r4_same(m: Map<int, int>, k: int, x: int, n: int)
    requires
        n <= k,
    ensures
        evens(m.insert(k, x), n) == evens(m, n),
    decreases n,
{
    // ? assert(n > 1 ==> evens(m.insert(k, x), n - 1) == evens(m, n - 1));
    if n > 0 {
        r4_same(m, k, x, n - 1);  // ◀ R4
    }
}

// R5 · `agree` compares ONE pair of halves. To compare all n pairs, use a proof fn that borrows the
// last pair out of the two maps (`m.tracked_borrow(i)`, GOAL m.contains_key(i)), calls agree on it,
// and calls itself for the first n - 1. Tracked maps pass as `tracked auths: &Map<…>`.
proof fn r5_below(
    tracked auths: &Map<int, GhostVarAuth<int>>,
    tracked halves: &Map<int, GhostVar<int>>,
    v: int,
    n: int,
)
    requires
        forall|i: int| #![trigger auths[i]] #![trigger auths.contains_key(i)]
            0 <= i < n ==> auths.contains_key(i) && auths[i]@ <= v,
        forall|j: int| #![trigger halves[j]] #![trigger halves.contains_key(j)]
            0 <= j < n ==> halves.contains_key(j) && halves[j].id() == auths[j].id(),
    ensures
        forall|i: int| 0 <= i < n ==> (#[trigger] halves[i])@ <= v,
    decreases n,
{
    if n > 0 {
        // ? assert(halves[n - 1]@ <= v);
        auths.tracked_borrow(n - 1).agree(halves.tracked_borrow(n - 1));  // ◀ R5
        r5_below(auths, halves, v, n - 1);  // ◀ R5
    }
}

// R6 · an atomic block whose ghost state g is a whole map. At the start of the ghost block the
// CONTEXT has the invariant for the value prev; at its end the invariant for next and the new g is
// a GOAL. Only entry i changes (R2), so the other players' entries still satisfy it, because prev
// <= next. `update prev -> next` names the two values. `let tracked mut best = f;` is needed
// because the parameter pattern Tracked(f) cannot be changed in place.
fn r6_record(p: &Peak, i: u32, x: u64, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<
    GhostVar<int>,
>)
    requires
        p.ok(),
        i < p.n,
        f.id() == p.ids@[i as int],
    ensures
        out@.id() == f.id(),
        out@@ == x,
{
    let tracked mut best = f;
    atomic_with_ghost!(&p.top => fetch_max(x); update prev -> next; ghost g => {
        // ? assert(next >= prev && next >= x);
        // ? assert(g[i as int]@ == f@);
        g.tracked_borrow_mut(i as int).update(&mut best, x as int);  // ◀ R6
        // ? assert(g[0]@ <= next);
    });
    Tracked(best)
}

// R7 · `fetch_add(2)` adds the GOAL prev + 2 <= u64::MAX. It is checked AFTER the ghost block, so
// facts that the block proves count for it, also facts about next. Here next == twice(g@), and only
// the lemma says how large twice(g@) can be. (In the ghost block prev and next are ints.)
fn r7_add_pair(p: &Pairs, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)
    requires
        p.ok(),
        f.id() == p.id@,
        0 <= f@ < 10,
    ensures
        out@@ == f@ + 1,
{
    let tracked mut mine = f;
    atomic_with_ghost!(&p.w => fetch_add(2); update prev -> next; ghost g => {
        g.update(&mut mine, f@ + 1);
        // ? assert(next == twice(g@));
        // ? assert(prev + 2 <= u64::MAX);
        lemma_twice(g@);  // ◀ R7
    });
    Tracked(mine)
}

// R8 · a loop that starts threads and pushes their handles. The closure's `ensures` becomes
// h.predicate(t) ==> …, and the invariant says it for every handle so far, together with the number
// of handles. Each closure takes over (`move`) its own clone d of the Arc; cloning copies the
// pointer, so *d is the same Vec as *v.
fn r8_fan_out(v: &Arc<Vec<u32>>) -> (hs: Vec<JoinHandle<u32>>)
    ensures
        hs.len() == v.len(),
        forall|j: int, t: u32| 0 <= j < v.len() && #[trigger] hs[j].predicate(t) ==> t == v[j],
{
    let mut hs: Vec<JoinHandle<u32>> = Vec::new();
    for i in 0..v.len()
        invariant
            hs.len() == i,  // ◀ R8
            forall|j: int, t: u32| 0 <= j < i && #[trigger] hs[j].predicate(t) ==> t == v[j],  // ◀ R8
    {
        let d = v.clone();
        let h = spawn(
            move || -> (t: u32)
                ensures t == d[i as int],  // ◀ R8
            { d[i] },
        );
        // ? assert(forall|t: u32| #[trigger] h.predicate(t) ==> t == v[i as int]);
        hs.push(h);
    }
    hs
}

// R9 · `AtomicU64::new(Ghost(k), v, Tracked(g))` has the GOAL that the struct's invariant holds for
// the first value v and the ghost state g, which moves into the atomic. k is the constant: the
// fields listed after `with` in the invariant, in that order and with their types. For Peak that is
// `with (ids, n)`, so k is a pair of a Ghost<Seq<Loc>> and a u32. In the CONTEXT afterwards the
// atomic is well formed and has the constant k. The struct must then get the same ids and n. Here
// is a Peak with one player, whose best is 0.
fn r9_solo() -> (r: (Peak, Tracked<GhostVar<int>>))
    ensures
        r.0.ok(),
        r.0.n == 1,
        r.1@.id() == r.0.ids@[0],
{
    let tracked (a, f) = GhostVarAuth::<int>::new(0);
    let ghost ids = seq![a.id()];
    let tracked mut g: Map<int, GhostVarAuth<int>> = Map::tracked_empty();
    proof { g.tracked_insert(0, a); }  // ◀ R9
    let top = AtomicU64::new(Ghost((Ghost(ids), 1u32)), 0, Tracked(g));
    // ? assert(top.well_formed() && top.constant() == (Ghost(ids), 1u32));
    (Peak { top, ids: Ghost(ids), n: 1 }, Tracked(f))
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 in a loop: make n ghost variables, all true, and keep their authorities in a map and
// their ids in a ghost Seq. The invariant is the ensures for the first i entries, plus log.len(),
// which says where the next id lands. Ghost steps in an exec loop go into `proof { … }`. A `log`
// that is only for the proof is a `Ghost<Seq<Loc>>`.
fn w1_all_up(n: u32) -> (r: (Tracked<Map<int, GhostVarAuth<bool>>>, Ghost<Seq<Loc>>))
    ensures
        forall|i: int| #![trigger r.0@[i]] #![trigger r.0@.contains_key(i)]
            0 <= i < n ==> r.0@.contains_key(i) && r.0@[i].id() == r.1@[i] && r.0@[i]@,
{
    let tracked mut g: Map<int, GhostVarAuth<bool>> = Map::tracked_empty();
    let ghost mut log: Seq<Loc> = Seq::empty();
    for i in 0..n
        invariant
            log.len() == i,
            forall|j: int| #![trigger g[j]] #![trigger g.contains_key(j)]
                0 <= j < i ==> g.contains_key(j) && g[j].id() == log[j] && g[j]@,
    {
        proof {
            let tracked (a, _f) = GhostVarAuth::<bool>::new(true);
            log = log.push(a.id());  // ◀ W1
            g.tracked_insert(i as int, a);  // ◀ W1
        }
    }
    (Tracked(g), Ghost(log))
}

// W2 · R1 + R6 + R8: give ONE thread a half out of a map. The proof takes the half out, and the
// `move` closure mentions it as Tracked(f): that moves it into the thread, like any captured value.
// What the fn knew about f is known in the closure too. The changed half comes back as the
// closure's result, and the closure's ensures says which variable it belongs to and its value.
fn w2_one_player(p: &Arc<Peak>, i: u32, x: u64, Tracked(fs): Tracked<Map<int, GhostVar<int>>>) -> (h:
    JoinHandle<Tracked<GhostVar<int>>>)
    requires
        p.ok(),
        i < p.n,
        fs.contains_key(i as int),
        fs[i as int].id() == p.ids@[i as int],
    ensures
        forall|t: Tracked<GhostVar<int>>| #[trigger]
            h.predicate(t) ==> t@.id() == p.ids@[i as int] && t@@ == x,
{
    let tracked mut rest = fs;
    let tracked f = rest.tracked_remove(i as int);
    let q = p.clone();
    // ? assert(f.id() == q.ids@[i as int]);
    spawn(
        move || -> (t: Tracked<GhostVar<int>>)
            ensures
                t@.id() == q.ids@[i as int],  // ◀ W2
                t@@ == x,  // ◀ W2
        { r6_record(&q, i, x, Tracked(f)) },
    )
}

// W3 · R5 + R6: one load, and a lemma about the whole map in its ghost block. `returning r` names the
// loaded value in the block. Whoever has all the players' halves learns that r is at least every
// player's best.
fn w3_read_peak(p: &Peak, Tracked(fs): Tracked<&Map<int, GhostVar<int>>>) -> (r: u64)
    requires
        p.ok(),
        forall|j: int| #![trigger fs[j]] #![trigger fs.contains_key(j)]
            0 <= j < p.n ==> fs.contains_key(j) && fs[j].id() == p.ids@[j],
    ensures
        forall|i: int| 0 <= i < p.n ==> (#[trigger] fs[i])@ <= r,
{
    atomic_with_ghost!(&p.top => load(); returning r; ghost g => {
        r5_below(&g, fs, r as int, p.n as int);  // ◀ W3
    })
}

} // verus!
