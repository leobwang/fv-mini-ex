/* Guide for H053 (Arc-style refcount: the last dropper reclaims).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H053_arc_refcount_last_dropper/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H053` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a concert hall, a locker).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, Option, u32/u64), and one atomic with
ghost state (struct_with_invariants!, atomic_with_ghost!).
*/
use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Hall: a concert hall with s seats, of which two always stay free. The ticket desk knows how many
// people are inside (count == Some(n)) and how many seats there are; each of them holds a ticket,
// and a ticket has the number of seats printed on it (seats == Some(s)). A field that is None means
// "this piece does not know it". op adds up the tickets of two pieces; two desks, or two different
// numbers of seats, make Clash, which cannot exist.
pub enum Hall {
    At { count: Option<nat>, tickets: nat, seats: Option<nat> },
    Clash,
}

pub open spec fn desk(n: nat, s: nat) -> Hall {
    Hall::At { count: Some(n), tickets: 0, seats: Some(s) }
}

pub open spec fn ticket(k: nat, s: nat) -> Hall {
    Hall::At { count: None, tickets: k, seats: Some(s) }
}

impl ResourceAlgebra for Hall {
    open spec fn valid(self) -> bool {
        match self {
            Hall::Clash => false,
            Hall::At { count, tickets, seats } => {
                &&& count matches Some(n) ==> tickets <= n
                &&& seats matches Some(s) ==> tickets + 2 <= s
                &&& count matches Some(n) ==> seats matches Some(s) ==> n + 2 <= s
            },
        }
    }

    open spec fn op(x: Self, y: Self) -> Self {
        match (x, y) {
            (Hall::At { count: c, tickets: j, seats: s }, Hall::At { count: d, tickets: k, seats: t }) => {
                if (c is None || d is None) && (s is None || t is None || s == t) {
                    Hall::At {
                        count: if c is None { d } else { c },
                        tickets: j + k,
                        seats: if s is None { t } else { s },
                    }
                } else {
                    Hall::Clash
                }
            },
            _ => Hall::Clash,
        }
    }

    proof fn associative(x: Self, y: Self, z: Self) {
    }

    proof fn commutative(x: Self, y: Self) {
    }

    proof fn valid_op(x: Self, y: Self) {
    }
}

impl PCM for Hall {
    open spec fn unit() -> Self {
        Hall::At { count: None, tickets: 0, seats: None }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// ==== Part R ==================================================================================

// Two drafts of one conjunct of valid. They are not used in an impl: as part of valid, each breaks
// the law valid_op (see the cheatsheet).
spec fn must_know(h: Hall) -> bool {
    h matches Hall::At { count, tickets, seats } && (count matches Some(n) ==> seats matches Some(s) && n + 2 <= s)
}

spec fn all_here(h: Hall) -> bool {
    h matches Hall::At { count, tickets, seats } && (count matches Some(n) ==> tickets == n)
}

// R1 · a conjunct of `valid` over fields that a piece may not know changes the GOAL LIST (the law
// valid_op: a part of a valid piece is valid) and the CONTEXT (what validate gives you). Write
// `f matches Some(x) ==> …` for each field it needs, so that it says nothing about a piece that
// does not know the field. Then ask what each KIND of piece can be refused: the desk's, a pile of
// tickets alone, both together.
proof fn r1_valid() {
    // ? assert(ticket(4, 6).valid());
    // ? assert(!ticket(5, 6).valid());
    // ? assert(!Hall::op(ticket(2, 6), ticket(3, 6)).valid());
    // ? assert(!Hall::op(desk(3, 9), ticket(4, 9)).valid());
    // ? assert(must_know(Hall::op(Hall::At { count: Some(3), tickets: 0, seats: None }, ticket(1, 9))));
    // ? assert(must_know(Hall::At { count: Some(3), tickets: 0, seats: None }));
    // ? assert(all_here(Hall::op(desk(3, 9), ticket(3, 9))) && !all_here(desk(3, 9)));
}

// R2 · `x.join(y)` then `.validate()` changes the CONTEXT: the joined piece has the value
// op(x.value(), y.value()), and validate says that this value is valid. When your valid refuses it,
// the known fact is false, and so every goal holds: these pieces cannot all exist.
proof fn r2_too_many(tracked x: Resource<Hall>, tracked y: Resource<Hall>)
    requires
        x.loc() == y.loc(),
        x.value() == ticket(2, 6),
        y.value() == ticket(3, 6),
    ensures
        false,
{
    // ? x.validate(); y.validate(); assert(false);
    let tracked both = x.join(y);
    // ? assert(both.value() == ticket(5, 6));
    both.validate();  // ◀ R2
}

// R3 · `d.update(new)` changes the GOAL: every piece that fits next to d.value() must still fit next
// to new (a frame-preserving update). The pieces of all other holders are among those, so ask what
// they may be. Selling a ticket when n + 2 == s fails for that reason. Then `split` hands
// the new ticket out.
proof fn r3_sell(tracked d: Resource<Hall>, n: nat, s: nat) -> (tracked out: (Resource<Hall>, Resource<Hall>))
    requires
        d.value() == desk(n, s),
        n + 3 <= s,  // ◀ R3
    ensures
        out.0.loc() == d.loc() && out.1.loc() == d.loc(),
        out.0.value() == desk(n + 1, s),
        out.1.value() == ticket(1, s),
{
    let tracked both = d.update(Hall::At { count: Some(n + 1), tickets: 1, seats: Some(s) });
    both.split(desk(n + 1, s), ticket(1, s))
}

// The same rule from the other side: somebody leaves. The desk can lower its count only after the
// ticket is joined in. Before that, the ticket is a piece of another holder.
proof fn r3_leave(tracked d: Resource<Hall>, tracked t: Resource<Hall>, n: nat, s: nat) -> (tracked out: Resource<Hall>)
    requires
        d.loc() == t.loc(),
        d.value() == desk(n, s),
        t.value() == ticket(1, s),
    ensures
        out.loc() == d.loc(),
        out.value() == desk((n - 1) as nat, s),
{
    let tracked both = d.join(t);
    both.update(desk((n - 1) as nat, s))
}

proof fn r3_desk_alone(tracked d: Resource<Hall>, n: nat, s: nat)
    requires
        d.value() == desk(n, s),
        n >= 1,
{
    // ? let tracked lower = d.update(desk((n - 1) as nat, s));
    // ? let tracked forged = d.update(Hall::At { count: Some(n), tickets: 1, seats: Some(s) });
}

// R4 · `d.validate_2(t)` (d a tracked &mut, t a tracked &) changes the CONTEXT like join and
// validate, but both pieces are still there afterwards, and d is unchanged. So a fact about the
// desk's count can be learned from a ticket before the ticket is used up.
proof fn r4_somebody_inside(tracked d: &mut Resource<Hall>, tracked t: &Resource<Hall>, n: nat, s: nat)
    requires
        old(d).loc() == t.loc(),
        old(d).value() == desk(n, s),
        t.value() == ticket(1, s),
    ensures
        *final(d) == *old(d),
        n >= 1,
{
    // ? d.validate(); assert(n >= 1);
    d.validate_2(t);  // ◀ R4
}

// R5 · `p.into_inner(Tracked(perm))` has GOALS: perm is the permission of this address, and the
// memory holds a value. It moves the value out, frees the memory and consumes perm. p itself can be
// copied freely; perm cannot. So whoever holds perm is the only one who can read or free, and only
// once. `PPtr::new(x)` makes both.
fn r5_empty_box(p: PPtr<u32>, Tracked(perm): Tracked<PointsTo<u32>>) -> (r: u32)
    requires
        perm.pptr() == p,  // ◀ R5
        perm.is_init(),  // ◀ R5
    ensures
        r == perm.value(),
{
    // ? let look = *p.borrow(Tracked(&perm)); assert(look == perm.value());
    // ? let early = p.into_inner(Tracked(perm));
    p.into_inner(Tracked(perm))
}

fn r5_new_box(x: u32) {
    let (p, Tracked(perm)) = PPtr::new(x);
    // ? assert(perm.pptr() == p && perm.is_init() && perm.value() == x);
}

// R6 · an atomic can own a permission: its ghost state is an Option<PointsTo<u32>>, and the
// invariant says for which values of the atomic it is there. Locker: taken == 0 means that the box
// is still full. swap(1) returns the old value, so exactly one caller ever sees 0.
// `tracked_swap(&mut mine, &mut g)` in the ghost block changes the CONTEXT: mine and g exchange
// their values, so the permission leaves the atomic and None stays there. That is allowed only in
// a step after which the invariant no longer asks for it.
struct_with_invariants!{
    pub struct Locker {
        pub taken: AtomicU64<_, Option<PointsTo<u32>>, _>,
        pub ptr: PPtr<u32>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on taken with (ptr) is (v: u64, g: Option<PointsTo<u32>>) {
            v == 0 ==> (g matches Some(p) && p.pptr() == ptr && p.is_init() && p.value() <= 100)
        }
    }
}

// Who comes too late gets the ticket back. In exec code a tracked value travels inside
// `Tracked(..)`, also as the payload of Err.
fn r6_take(l: &Locker, Tracked(t): Tracked<Resource<Hall>>) -> (r: Result<u32, Tracked<Resource<Hall>>>)
    requires
        l.ok(),
    ensures
        r matches Ok(x) ==> x <= 100,
        r matches Err(b) ==> b@ == t,
{
    let tracked mut mine: Option<PointsTo<u32>> = None;
    // ? atomic_with_ghost!(&l.taken => load(); ghost g => { tracked_swap(&mut mine, &mut g); });
    let prev = atomic_with_ghost!(&l.taken => swap(1); ghost g => {
        tracked_swap(&mut mine, &mut g);  // ◀ R6
    });
    if prev == 0 {
        Ok(l.ptr.into_inner(Tracked(mine.tracked_unwrap())))
    } else {
        // ? let x = l.ptr.into_inner(Tracked(mine.tracked_unwrap()));
        Err(Tracked(t))
    }
}

// R7 · `fetch_sub(1)` has the GOAL that the value is at least 1, and it is checked with what the
// ghost block has established. `update prev -> next;` names the values before and after the
// operation for the block. Door: the atomic people counts who is inside, and owns the desk's piece.
// Somebody who leaves hands in a ticket, and this ticket is the reason why the count is not 0.
struct_with_invariants!{
    pub struct Door {
        pub people: AtomicU64<_, Resource<Hall>, _>,
        pub seats: Ghost<nat>,
        pub loc: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on people with (seats, loc) is (v: u64, g: Resource<Hall>) {
            &&& g.loc() == loc@
            &&& g.value() == desk(v as nat, seats@)
        }
    }
}

fn r7_leave(d: &Door, Tracked(t): Tracked<Resource<Hall>>) -> (inside_before: u64)
    requires
        d.ok(),
        t.loc() == d.loc@,
        t.value() == ticket(1, d.seats@),
    ensures
        inside_before >= 1,
{
    // ? atomic_with_ghost!(&d.people => fetch_sub(1); update prev -> next; ghost g => { r4_somebody_inside(&mut g, &t, prev as nat, d.seats@); });
    atomic_with_ghost!(&d.people => fetch_sub(1); update prev -> next; ghost g => {
        r4_somebody_inside(&mut g, &t, prev as nat, d.seats@);  // ◀ R7
        // ? assert(next == prev - 1 && next >= 0);
        g = r3_leave(g, t, prev as nat, d.seats@);
    })
}

// R8 · `AtomicU64::new(Ghost(k), v, Tracked(g))` has the GOAL that the invariant holds for v and g.
// k is the tuple of the fields listed after `with`, with their types (a Ghost field stays a Ghost).
// g moves into the atomic. A spec expression such as g.loc() may still mention it afterwards, but no
// proof fn can use it any more.
fn r8_open_door(s: u64) -> (d: Door)
    requires
        s >= 2,  // ◀ R8
    ensures
        d.ok(),
        d.seats@ == s,
{
    let ghost seats = s as nat;
    let tracked g = Resource::alloc(desk(0, seats));
    let ghost loc = g.loc();
    // ? let bad = Door { people: AtomicU64::new(Ghost((Ghost(seats), Ghost(loc))), 1, Tracked(g)), seats: Ghost(seats), loc: Ghost(loc) }; return bad;
    let people = AtomicU64::new(Ghost((Ghost(seats), Ghost(loc))), 0, Tracked(g));
    // ? let ghost late = g.loc();
    // ? proof { g.validate(); }
    Door { people, seats: Ghost(seats), loc: Ghost(loc) }
}

// ==== Part W ==================================================================================

// W1 · R6 + R7: one atomic that owns a pair. g.0 is the desk's piece and g.1 the permission of a box
// with a lamp, which is there while 5 or more people are inside. Whoever takes the number from 5 to
// 4 takes the lamp away. An ordinary `if` on prev works in the ghost block, and g.0 and g.1 are
// changed one at a time. After the block, the result of fetch_sub is the exec twin of prev.
// w1_open_room makes such an atomic (R8): its ghost state is one tracked pair.
struct_with_invariants!{
    pub struct Room {
        pub people: AtomicU64<_, (Resource<Hall>, Option<PointsTo<u32>>), _>,
        pub ptr: PPtr<u32>,
        pub seats: Ghost<nat>,
        pub loc: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on people with (ptr, seats, loc) is (v: u64, g: (Resource<Hall>, Option<PointsTo<u32>>)) {
            &&& g.0.loc() == loc@
            &&& g.0.value() == desk(v as nat, seats@)
            &&& v >= 5 ==> (g.1 matches Some(p) && p.pptr() == ptr && p.is_init())
        }
    }
}

// Five people are inside from the start, so the lamp must be there from the start.
fn w1_open_room(x: u32, Ghost(s): Ghost<nat>, Tracked(d): Tracked<Resource<Hall>>) -> (m: Room)
    requires
        d.value() == desk(5, s),
    ensures
        m.ok(),
{
    let (ptr, Tracked(lamp)) = PPtr::new(x);
    let ghost loc = d.loc();
    // ? let dark = AtomicU64::new(Ghost((ptr, Ghost(s), Ghost(loc))), 5, Tracked((d, None))); return Room { people: dark, ptr, seats: Ghost(s), loc: Ghost(loc) };
    let people = AtomicU64::new(Ghost((ptr, Ghost(s), Ghost(loc))), 5, Tracked((d, Some(lamp))));
    Room { people, ptr, seats: Ghost(s), loc: Ghost(loc) }
}

fn w1_leave(m: &Room, Tracked(t): Tracked<Resource<Hall>>) -> (lamp: Option<u32>)
    requires
        m.ok(),
        t.loc() == m.loc@,
        t.value() == ticket(1, m.seats@),
{
    let tracked mut mine: Option<PointsTo<u32>> = None;
    let was = atomic_with_ghost!(&m.people => fetch_sub(1); update prev -> next; ghost g => {
        r4_somebody_inside(&mut g.0, &t, prev as nat, m.seats@);  // ◀ W1
        if prev == 5 {
            tracked_swap(&mut mine, &mut g.1);  // ◀ W1
        }
        g.0 = r3_leave(g.0, t, prev as nat, m.seats@);
    });
    if was == 5 {
        Some(m.ptr.into_inner(Tracked(mine.tracked_unwrap())))
    } else {
        // ? let now = m.people.load(); if now == 4 { let x = m.ptr.into_inner(Tracked(mine.tracked_unwrap())); }
        None
    }
}

// W2 · R3 + R7: a piece that is made in the ghost block leaves it through a tracked Option. Two
// friends share one piece with two tickets. One of them leaves, the other stays and gets a piece
// with one ticket. `let tracked (x, y) = …;` names both halves of a tracked pair, whether it comes
// from split or from a proof fn of your own. They exist only until the end of the block, and
// `mine = Some(stay);` changes the CONTEXT after it: mine is known to be filled, and with what.
fn w2_one_stays(d: &Door, Tracked(t): Tracked<Resource<Hall>>) -> (r: Tracked<Resource<Hall>>)
    requires
        d.ok(),
        t.loc() == d.loc@,
        t.value() == ticket(2, d.seats@),
    ensures
        r@.loc() == d.loc@,
        r@.value() == ticket(1, d.seats@),
{
    let tracked mut mine: Option<Resource<Hall>> = None;
    atomic_with_ghost!(&d.people => fetch_sub(1); update prev -> next; ghost g => {
        let tracked (out, stay) = t.split(ticket(1, d.seats@), ticket(1, d.seats@));
        r4_somebody_inside(&mut g, &out, prev as nat, d.seats@);
        g = r3_leave(g, out, prev as nat, d.seats@);
        mine = Some(stay);  // ◀ W2
    });
    // ? assert(mine matches Some(p) && p.value() == ticket(1, d.seats@));
    // ? return Tracked(stay);
    Tracked(mine.tracked_unwrap())
}

} // verus!
