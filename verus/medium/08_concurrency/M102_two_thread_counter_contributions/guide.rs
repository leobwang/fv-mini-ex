/* Guide for M102 (Two threads, one counter, ghost contributions).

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
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M102_two_thread_counter_contributions/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M102` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a stock that is sold, no counter).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, proof fn, tuples), E073 (the two halves
GhostVarAuth/GhostVar: id, agree, update), E074 and E099 (spawn with a closure that has an ensures,
h.predicate, a tracked value handed back by a thread), E076 (struct_with_invariants! and
atomic_with_ghost! with one ghost authority).
*/
use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::thread::{spawn, JoinHandle};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Stock: a shop has 10 boxes, and the atomic `left` is the number still there. Two customers, X
// and Y, come at any time. X buys 3 boxes at once, or none; Y buys 5 at once, or none. Two ghost
// variables record what each has bought so far, x and y. Their authorities are stored with the
// atomic: g.0 holds x and g.1 holds y. Each customer keeps the other half of his own variable.
// `with (idx, idy)` lets the invariant mention these two ghost fields.
pub open spec fn rule(v: int, x: int, y: int) -> bool {
    &&& v == 10 - x - y
    &&& 0 <= x <= 3
    &&& 0 <= y <= 5
}

struct_with_invariants!{
    pub struct Stock {
        pub left: AtomicU64<_, (GhostVarAuth<int>, GhostVarAuth<int>), _>,
        pub idx: Ghost<Loc>,
        pub idy: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on left with (idx, idy) is (v: u64, g: (GhostVarAuth<int>, GhostVarAuth<int>)) {
            &&& g.0.id() == idx@
            &&& g.1.id() == idy@
            &&& rule(v as int, g.0@, g.1@)
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `g.0.agree(f);` in the ghost block changes the CONTEXT: g.0@ == f@. When the atomic stores a
// pair of authorities, g.0 and g.1 are used one at a time, and an ordinary `if` on an exec bool
// chooses between them. A customer who holds one half then knows his own part exactly, but about
// the other part only what `rule` says. So he gets a bound on the stock, not its value.
fn r1_own_part(s: &Stock, is_x: bool, Tracked(f): Tracked<&GhostVar<int>>) -> (r: u64)
    requires
        s.ok(),
        f.id() == if is_x { s.idx@ } else { s.idy@ },
    ensures
        r <= 10 - f@,
{
    let r = atomic_with_ghost!(&s.left => load(); ghost g => {
        if is_x {
            g.0.agree(f);  // ◀ R1
        } else {
            g.1.agree(f);  // ◀ R1
        }
    });
    // ? assert(r == 10 - f@);
    // ? assert(r >= 2);
    r
}

// R2 · every conjunct of an invariant plays two roles. It is CONTEXT at the start of an atomic
// operation and a GOAL at its end. An invariant that every operation keeps is called INDUCTIVE,
// and this can be tested with plain ints, with no atomic at all, as here: before X buys,
// x == 0; after it, v is 3 less and x == 3. plan is a copy of rule without the lower limits (a
// copy, so that your toggles stay in this entry). Each customer needs the limit on the OTHER one.
pub open spec fn plan(v: int, x: int, y: int) -> bool {
    &&& v == 10 - x - y
    &&& x <= 3  // ◀ R2
    &&& y <= 5  // ◀ R2
}

// low limits the total instead of the parts. It is true at every moment of every run, but it is
// not inductive: it also allows x == 0 with y == 8, and X's purchase breaks it from there.
pub open spec fn low(v: int, x: int, y: int) -> bool {
    &&& v == 10 - x - y
    &&& v >= 2
}

proof fn r2_inductive(v: int, x: int, y: int)
    requires
        plan(v, x, y),
    ensures
        x == 0 ==> v >= 3 && plan(v - 3, 3, y),
        y == 0 ==> v >= 5 && plan(v - 5, x, 5),
{
    // ? assert(low(v, x, y));
    // ? assert(forall|w: int, z: int| #[trigger] low(w, 0, z) ==> low(w - 3, 3, z));
}

// R3 · a writing operation with an `update` of your own part. The customer gives his half f away
// and gets it back changed; to change it, rebind it first (`let tracked mut mine = f;`). In the
// block, `g.0.update(&mut mine, 3);` moves both halves of x to 3, and the invariant must hold again
// for the new stock: a GOAL. The block leaves g.1 alone, so what rule says about y still holds.
// The first two probes leave the update out. The second also shows how to see WHICH part of the
// invariant fails: `update prev -> next;` names the values before and after the operation, and an
// assert at the end of the block has a readable ✔/✘ tree. The third probe splits the purchase into
// a load and a store: Y may buy in between, and the store would undo his purchase.
fn r3_x_buys(s: &Stock, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)
    requires
        s.ok(),
        f.id() == s.idx@,
        f@ == 0,
    ensures
        out@.id() == f.id(),
        out@@ == 3,
{
    let tracked mut mine = f;
    // ? atomic_with_ghost!(&s.left => fetch_sub(3); ghost g => { g.0.agree(&mine); });
    // ? atomic_with_ghost!(&s.left => fetch_sub(3); update prev -> next; ghost g => { g.0.agree(&mine); assert(rule(next as int, g.0@, g.1@)); });
    // ? let v = atomic_with_ghost!(&s.left => load(); ghost g => { g.0.agree(&mine); }); atomic_with_ghost!(&s.left => store(v - 3); ghost g => { g.0.update(&mut mine, 3); });
    atomic_with_ghost!(&s.left => fetch_sub(3); ghost g => { g.0.update(&mut mine, 3); });  // ◀ R3
    Tracked(mine)
}

// R4 · `Arc<T>` is a shared pointer: `s.clone()` makes a second pointer to the same Stock, and Verus
// knows that both point to the same value, so s.ok() is known for the clone too (CONTEXT). A `move`
// closure takes a pointer with it, so the new thread keeps the Stock alive by itself. Where a
// `&Stock` is wanted, `&s` is accepted. What the caller learns is only the closure's ensures.
fn r4_watch(s: Arc<Stock>) -> (h: JoinHandle<u64>)
    requires
        s.ok(),  // ◀ R4
    ensures
        forall|r: u64| #[trigger] h.predicate(r) ==> 2 <= r <= 10,
{
    let s2 = s.clone();
    // ? assert(s2.ok());
    let h = spawn(
        move || -> (r: u64)
            ensures
                2 <= r,  // ◀ R4
                r <= 10,  // ◀ R4
        { atomic_with_ghost!(&s2.left => load(); ghost g => { }) },
    );
    // ? let again = s;
    // ? let again = s2;
    h
}

// ==== Part W ==================================================================================

// W1 · R1 + R4: a thread that owns a ghost half. Customer Y's half f moves into the thread, which
// uses it to look at the stock (r1_own_part) and hands it back next to the number. After the join
// the caller knows about the returned half only what the closure promises: which variable it
// belongs to, and its value. In the closure's ensures f still means the half as it was passed in.
fn w1_look(s: Arc<Stock>, Tracked(f): Tracked<GhostVar<int>>) -> (h: JoinHandle<
    (u64, Tracked<GhostVar<int>>),
>)
    requires
        s.ok(),
        f.id() == s.idy@,
    ensures
        forall|t: (u64, Tracked<GhostVar<int>>)| #[trigger]
            h.predicate(t) ==> t.0 <= 10 - f@ && t.1@.id() == f.id() && t.1@@ == f@,
{
    spawn(
        move || -> (t: (u64, Tracked<GhostVar<int>>))
            ensures
                t.0 <= 10 - f@,  // ◀ W1
                t.1@.id() == f.id(),  // ◀ W1
                t.1@@ == f@,  // ◀ W1
        {
            let r = r1_own_part(&s, false, Tracked(&f));
            (r, Tracked(f))
        },
    )
}

// W2 · R1 twice: whoever holds BOTH halves knows both parts, so nobody can change the stock, and the
// value that a load returns is exact. Here it answers a question about x@ and y@ that compiled code
// cannot ask directly: have both customers bought?
fn w2_both_bought(
    s: &Stock,
    Tracked(x): Tracked<&GhostVar<int>>,
    Tracked(y): Tracked<&GhostVar<int>>,
) -> (r: bool)
    requires
        s.ok(),
        x.id() == s.idx@,
        y.id() == s.idy@,
    ensures
        r == (x@ == 3 && y@ == 5),
{
    let v = atomic_with_ghost!(&s.left => load(); ghost g => {
        g.0.agree(x);  // ◀ W2
        g.1.agree(y);  // ◀ W2
    });
    // ? assert(v == 10 - x@ - y@);
    v == 2
}

} // verus!
