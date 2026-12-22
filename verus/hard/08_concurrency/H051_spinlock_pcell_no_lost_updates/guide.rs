/* Guide for H051 (Spinlock over a cell: no lost updates).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H051_spinlock_pcell_no_lost_updates/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H051` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a parcel locker, no lock).
Assumed: Verus basics (fn, requires/ensures, &mut with old/final, for loops with invariants,
Option and Result, spec fn, proof fn), E098 (PCell and its permission), E073 (the two halves
GhostVarAuth/GhostVar: id, agree, update), E076 and M102 (struct_with_invariants! and
atomic_with_ghost! with authorities stored in the atomic).
*/
use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicBool, atomic_with_ghost};
use vstd::cell::CellId;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::set::{GhostSetAuth, GhostSingleton};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Locker: a parcel locker with one shelf, a cell that holds the parcel's weight (at most 100).
// `full` is true while a parcel lies there for anybody to collect. The permission for the shelf is
// stored with the atomic while the locker is full. Whoever empties the locker takes the
// permission along, and needs it to put the next parcel in.
pub open spec fn rule(id: CellId, full: bool, inside: Option<PointsTo<u32>>) -> bool {
    if full {
        inside matches Some(p) && p.id() == id && *p.value() <= 100
    } else {
        inside is None
    }
}

struct_with_invariants!{
    pub struct Locker {
        pub full: AtomicBool<_, Option<PointsTo<u32>>, _>,
        pub shelf: PCell<u32>,
        pub id: Ghost<CellId>,
    }

    pub open spec fn ok(&self) -> bool {
        predicate {
            self.id@ == self.shelf.id()
        }

        invariant on full with (id) is (v: bool, g: Option<PointsTo<u32>>) {
            rule(id@, v, g)
        }
    }
}

// Slip: a numbered slip, a tracked value that exists once per id and number. s@ is its number.
pub type Slip = GhostSingleton<nat>;

// Booth: a voting booth. While it is closed (open is false), slip number 3 lies inside. The clerk
// takes the slip out when he opens the booth, and keeps it.
struct_with_invariants!{
    pub struct Booth {
        pub open: AtomicBool<_, Option<Slip>, _>,
        pub id: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on open with (id) is (v: bool, g: Option<Slip>) {
            !v ==> (g matches Some(s) && s.id() == id@ && s@ == 3)
        }
    }
}

// Jar: a jar of coins that weigh 5 each. The cell holds the weight, and a ghost variable the number
// of coins. The jar has the authority half `coins`; the owner keeps the other half.
pub tracked struct Jar {
    pub perm: PointsTo<u32>,
    pub coins: GhostVarAuth<int>,
}

impl Jar {
    pub open spec fn ok(self, c: PCell<u32>, var: Loc) -> bool {
        &&& self.perm.id() == c.id()
        &&& self.coins.id() == var
        &&& 0 <= self.coins@ <= 1000
        &&& *self.perm.value() == 5 * self.coins@
    }
}

// ==== Part R ==================================================================================

// R1 · an invariant with one case per value of the flag. It is a spec fn of the flag and of what is
// stored next to it: `if full { … } else { … }`. Whoever finds the flag true learns the first case
// (CONTEXT), and whoever leaves it true must prove the first case (GOAL). draft is a copy of rule,
// so that your toggles stay in this entry. Everything the taker needs must be said in the case he
// meets: that something is there, which cell it is for, and what the cell may hold.
pub open spec fn draft(id: CellId, full: bool, inside: Option<PointsTo<u32>>) -> bool {
    if full {
        &&& inside is Some  // ◀ R1
        &&& inside->0.id() == id  // ◀ R1
        &&& *inside->0.value() <= 100  // ◀ R1
    } else {
        inside is None
    }
}

proof fn r1_take(
    id: CellId,
    full: bool,
    tracked inside: Option<PointsTo<u32>>,
) -> (tracked p: PointsTo<u32>)
    requires
        draft(id, full, inside),
        full,  // ◀ R1
    ensures
        p.id() == id,
        *p.value() <= 100,
{
    // ? assert(draft(id, false, None));
    // ? assert(draft(id, false, inside));
    inside.tracked_unwrap()
}

// R2 · making the atomic. `AtomicBool::new(Ghost(k), v, Tracked(g))` adds a GOAL: the invariant for the
// start value v, the ghost content g and the constant k. k is the `with` field as it stands in the
// struct: here that field is a Ghost<CellId>, so the argument is Ghost(Ghost(id)). Read an id with
// `let ghost` BEFORE its object moves into the struct. When the atomic stores a pair, g is a pair too,
// with its own parentheses inside those of Tracked: r2_pair.
fn r2_first_parcel(w: u32) -> (r: Locker)
    requires
        w <= 100,  // ◀ R2
    ensures
        r.ok(),
{
    let (shelf, Tracked(perm)) = PCell::new(w);
    let ghost id = shelf.id();
    // ? return Locker { full: AtomicBool::new(Ghost(Ghost(id)), false, Tracked(Some(perm))), shelf, id: Ghost(id) };
    // ? return Locker { full: AtomicBool::new(Ghost(id), true, Tracked(Some(perm))), shelf, id: Ghost(id) };
    let full = AtomicBool::new(Ghost(Ghost(id)), true, Tracked(Some(perm)));
    Locker { full, shelf, id: Ghost(id) }
}

fn r2_pair(Tracked(s): Tracked<Slip>) -> (r: Tracked<(Option<Slip>, Option<PointsTo<u32>>)>)
    ensures
        r@.0 is Some,
        r@.1 is None,
{
    // ? return Tracked(Some(s), None);
    // ? return Tracked((None, None));
    Tracked((Some(s), None))
}

// R3 · unique tokens. `GhostSetAuth::<nat>::new(Set::empty())` gives an authority over a set, and
// `a.insert(k)` a token for the new member k (a GOAL: k is not a member yet). All tokens of one
// authority have its id. `x.disjoint(y)` changes the CONTEXT: two tokens with one id have
// different numbers. x is `&mut` (unchanged), y is `&`; both ids must be equal (a GOAL). An owned
// parameter cannot be lent as `&mut` before it is rebound: `let tracked mut x = x;`.
proof fn r3_two_slips() -> (tracked r: (Slip, Slip))
    ensures
        r.0.id() == r.1.id(),
        r.0@ == 3,
        r.1@ == 8,
{
    let tracked (mut a, _none) = GhostSetAuth::<nat>::new(Set::empty());
    let tracked s = a.insert(3);
    let tracked t = a.insert(8);
    // ? let tracked twice = a.insert(3);
    (s, t)
}

proof fn r3_only_one(tracked x: Slip, tracked y: &Slip)
    requires
        x.id() == y.id(),  // ◀ R3
        x@ == 3,
        y@ == 3,
    ensures
        false,
{
    let tracked mut x = x;
    x.disjoint(y);  // ◀ R3
}

// R4 · `compare_exchange(old, new)` on an AtomicBool: in one step, if the value is `old`, it becomes
// `new` and the result is Ok(old); otherwise nothing changes and the result is Err(the value).
// `returning res;` names the result, so that the ghost block can ask which case it is (CONTEXT).
// The block is one piece of code for both cases: use an ordinary `if`. Here old and new are both
// true, so the operation only looks.
fn r4_look(k: &Locker) -> (r: bool)
    requires
        k.ok(),
{
    let res = atomic_with_ghost!(&k.full => compare_exchange(true, true); returning res; ghost g => {
        // ? assert(g is Some);
        if res is Ok {
            // ? assert(g is Some && g->0.id() == k.id@);
        } else {
            // ? assert(g is None);
        }
    });
    // ? let res = atomic_with_ghost!(&k.full => compare_exchange(true, false); returning res; ghost g => { });
    match res {
        Ok(_) => true,
        Err(_) => false,
    }
}

// R5 · `tracked_swap(&mut g, &mut out)` exchanges two tracked values, so it moves something out of the
// atomic and leaves something else in its place, in the same step as the exec change (CONTEXT for
// `out`, and the block's GOAL for `g`). Prepare `out` before the block with what shall go in: here
// None. After the block, `out.tracked_unwrap()` opens it (GOAL: out is Some). To see which part of
// an invariant fails at the end of a block, assert it there, on `next`, the new value of the flag.
fn r5_collect(k: &Locker) -> (r: Option<Tracked<PointsTo<u32>>>)
    requires
        k.ok(),
    ensures
        r matches Some(p) ==> p@.id() == k.shelf.id() && *p@.value() <= 100,
{
    let tracked mut out: Option<PointsTo<u32>> = None;
    let res = atomic_with_ghost!(&k.full => compare_exchange(true, false); update prev -> next; returning res; ghost g => {
        if res is Ok {
            tracked_swap(&mut g, &mut out);  // ◀ R5
        }
        assert(rule(k.id@, next, g));
    });
    // ? assert(out is Some);
    match res {
        Ok(_) => Some(Tracked(out.tracked_unwrap())),
        Err(_) => None,
    }
}

// R6 · evidence that is lent. `seen` is a proof-only Option<&Slip>. When it is Some, the caller shows
// slip number 3, so that slip cannot lie inside, and the booth must be open. In the branch where
// the booth is found closed, the two slips contradict each other: `false` is known, so nothing that
// the branch does to g matters, and the postcondition only has to hold on the other branch. The
// compiled code cannot see `seen`. It really has to look at `open`.
fn r6_is_open(b: &Booth, Tracked(seen): Tracked<Option<&Slip>>) -> (r: bool)
    requires
        b.ok(),
        seen matches Some(s) ==> s.id() == b.id@ && s@ == 3,
    ensures
        seen is Some ==> r,
{
    // ? if seen.is_some() { return true; }
    let r = atomic_with_ghost!(&b.open => load(); returning r; ghost g => {
        if !r && seen is Some {
            // ? assert(g is Some && g->0@ == 3);
            r3_only_one(g.tracked_take(), seen.tracked_unwrap());  // ◀ R6
            // ? assert(false);
        }
    });
    r
}

// R7 · `p.is_exclusive(q)` for two permissions changes the CONTEXT: they are for different cells. A
// permission exists once, so if yours is for the shelf, the one stored in the atomic cannot be. That
// is how the holder of a permission knows the flag without looking. p is `&mut` (unchanged), q is
// `&`; `g.tracked_borrow()` lends the content of g. Here swap(true) also returns the old flag.
fn r7_put(k: &Locker, Tracked(p): Tracked<PointsTo<u32>>) -> (was_full: bool)
    requires
        k.ok(),
        p.id() == k.shelf.id(),
        *p.value() <= 100,  // ◀ R7
    ensures
        !was_full,
{
    let tracked mut p = p;
    atomic_with_ghost!(&k.full => swap(true); update prev -> next; ghost g => {
        // ? assert(g is Some ==> !prev);
        if g is Some {
            p.is_exclusive(g.tracked_borrow());  // ◀ R7
        }
        // ? assert(!prev);
        g = Some(p);
        assert(rule(k.id@, next, g));
    })
}

// The stored permission may be a field of a stored struct. Then lend the struct, and take a reference to
// its field: `&(..).perm`.
proof fn r7_not_in_a_jar(tracked p: PointsTo<u32>, tracked stored: &Option<Jar>)
    requires
        stored matches Some(j) ==> j.perm.id() == p.id(),
    ensures
        stored is None,
{
    let tracked mut p = p;
    if stored is Some {
        // ? p.is_exclusive(stored.tracked_borrow().perm);
        p.is_exclusive(&stored.tracked_borrow().perm);  // ◀ R7
    }
}

// R8 · a critical section on a borrowed payload. `j` is a tracked `&mut` to a struct, so its fields can
// be lent one at a time: `Tracked(&j.perm)` to read, `Tracked(&mut j.perm)` to write. The cell and the
// ghost number are changed by different lines, and in between j.ok is false. That is fine: it is a
// GOAL only at the end. `j.coins.update(h, v)` also says that the halves agreed before (CONTEXT),
// which is why the exec `x - 5` cannot underflow. h is already a `&mut`: pass it as it is.
fn r8_take_coin(
    c: &PCell<u32>,
    Tracked(j): Tracked<&mut Jar>,
    Tracked(h): Tracked<&mut GhostVar<int>>,
)
    requires
        old(j).ok(*c, old(h).id()),
        old(h)@ >= 1,  // ◀ R8
    ensures
        final(j).ok(*c, old(h).id()),
        final(h).id() == old(h).id(),
        final(h)@ == old(h)@ - 1,
{
    let x = c.read(Tracked(&j.perm));
    // ? let y = x - 5;
    proof { j.coins.update(h, h@ - 1); }  // ◀ R8
    // ? assert(j.ok(*c, h.id()));
    c.write(Tracked(&mut j.perm), x - 5);  // ◀ R8
}

// `GhostVarAuth::<int>::new(v)` makes both halves of a new ghost variable: one new id, the value v
// (CONTEXT). The first half goes into the payload, the second to the owner.
fn r8_new_jar(n: u32) -> (r: (PCell<u32>, Tracked<Jar>, Tracked<GhostVar<int>>))
    requires
        n <= 1000,  // ◀ R8
    ensures
        r.1@.ok(r.0, r.2@.id()),
        r.2@@ == n,
{
    let (c, Tracked(perm)) = PCell::new(5 * n);
    let tracked (coins, h) = GhostVarAuth::<int>::new(n as int);
    // ? assert(coins.id() == h.id() && coins@ == h@);
    // ? let tracked (coins, _h2) = GhostVarAuth::<int>::new(n as int);
    (c, Tracked(Jar { perm, coins }), Tracked(h))
}

// `j.coins.agree(h)` changes nothing and says that both halves have the same value (CONTEXT). The
// authority stands before the dot, and the other half is lent as `&`: h is already a `&` here. The
// ids must be equal (a GOAL).
fn r8_weigh(c: &PCell<u32>, Tracked(j): Tracked<&Jar>, Tracked(h): Tracked<&GhostVar<int>>) -> (w: u32)
    requires
        j.ok(*c, h.id()),
    ensures
        w == 5 * h@,
{
    let w = c.read(Tracked(&j.perm));
    // ? assert(w == 5 * j.coins@);
    proof { j.coins.agree(h); }  // ◀ R8
    w
}

// R9 · a loop that passes an owned tracked value round. draw takes the ticket roll by value and gives
// it back with one ticket less, or unchanged. In a loop keep it in an exec variable `t` of type
// Tracked<..>, and store the returned one in it. The loop has forgotten everything about t except
// the invariant (CONTEXT), so say there what t still is: its id, and its number in terms of the
// start value `roll`.
pub tracked struct Roll {
    pub auth: GhostVarAuth<int>,
    pub half: GhostVar<int>,
}

impl Roll {
    pub open spec fn left(self) -> int {
        self.half@
    }

    pub open spec fn ok(self) -> bool {
        self.auth.id() == self.half.id()
    }
}

fn draw(Tracked(roll): Tracked<Roll>, lucky: bool) -> (r: (bool, Tracked<Roll>))
    requires
        roll.ok(),
    ensures
        r.1@.ok(),
        r.0 ==> r.1@.left() == roll.left() - 1,
        !r.0 ==> r.1@.left() == roll.left(),
        lucky ==> r.0,
{
    let tracked mut roll = roll;
    if lucky {
        let ghost v = roll.half@;
        proof { roll.auth.update(&mut roll.half, v - 1); }
    }
    (lucky, Tracked(roll))
}

fn r9_draw_many(Tracked(roll): Tracked<Roll>, lucky: bool, n: u32) -> (r: (u32, Tracked<Roll>))
    requires
        roll.ok(),
    ensures
        r.1@.left() == roll.left() - r.0,
        lucky ==> r.0 == n,
{
    let mut t = Tracked(roll);
    let mut got: u32 = 0;
    for i in 0..n
        invariant
            t@.ok(),  // ◀ R9
            t@.left() == roll.left() - got,  // ◀ R9
            got <= i,  // ◀ R9
            lucky ==> got == i,  // ◀ R9
    {
        let (yes, t2) = draw(t, lucky);
        // ? assert(t2@.left() < roll.left());
        t = t2;
        if yes {
            got = got + 1;
        }
    }
    // ? let again = Tracked(roll);
    (got, t)
}

// ==== Part W ==================================================================================

// W1 · R5 + R7: take the permission out, work with it, and put it back. If the locker is empty,
// nothing happened. If not, the permission is ours alone between the two atomic steps, and other
// threads find the locker empty meanwhile. `p.get()` turns the Tracked<..> in the Some arm into a
// tracked variable.
fn w1_lighter(k: &Locker) -> (r: bool)
    requires
        k.ok(),
{
    match r5_collect(k) {
        Some(p) => {
            let tracked mut p = p.get();
            let w = k.shelf.read(Tracked(&p));
            k.shelf.write(Tracked(&mut p), w / 2);
            // ? k.shelf.write(Tracked(&mut p), w + 1);
            r7_put(k, Tracked(p));
            // ? let w = k.shelf.read(Tracked(&p));
            true
        },
        None => false,
    }
}

// W2 · R6, used by a caller. He owns the evidence, so he lends it as `Tracked(Some(s))` and knows that
// the answer is yes. The other branch is dead code: `unreached()` has the type that the branch needs,
// and the GOAL false, which is known there.
fn w2_vote(b: &Booth, Tracked(s): Tracked<&Slip>) -> (r: u32)
    requires
        b.ok(),
        s.id() == b.id@,
        s@ == 3,  // ◀ W2
    ensures
        r == 1,
{
    let open = r6_is_open(b, Tracked(Some(s)));
    // ? let open = r6_is_open(b, Tracked(None));
    if open {
        1
    } else {
        unreached()
    }
}

} // verus!
