// H051 | Spinlock over a cell: no lost updates | 1-2 h | compare_exchange in atomic_with_ghost!, a permission and ghost authorities stored in a lock, tracked_swap, user tokens as evidence that the lock is free, learner-written lock invariant, loop over owned tracked values
// GOAL
//   Two users, A and B, share a counter: a u64 in cell, a PCell. It is not atomic. It can be read
//   or written only with its permission perm (PointsTo<u64>), a proof-only value that exists
//   once. A hand-built spinlock guards it. locked is an atomic bool, true while a user holds the
//   lock, and perm is stored with it while the lock is free. A user takes the lock by changing
//   locked from false to true in one atomic step, which also hands him perm, and puts perm back
//   on release.
//   Prove that no increment is lost. Each user has a ghost variable that counts his own
//   increments (M102). Its authority half, a or b (GhostVarAuth<int>), travels with perm in a
//   Payload. The user keeps the other half, f (GhostVar<int>). payload_ok says that the cell
//   holds a@ + b@.
//   Each user also owns one Token t (GhostSingleton<nat>), with t@ < 2. No two tokens with the
//   same id have the same t@, so there are at most two. try_lock takes the user's token, and
//   unlock gives it back: the lock keeps it in between. So whoever can show both tokens knows
//   that the lock is free. l is a lock, and l.ids@ has all the names: a CellId for the cell, a
//   Loc for each ghost object.
//   Write lock_inv (what is stored with locked in each state), then the functions. try_lock makes
//   one attempt and may be refused (Err). Always refusing would be useless, so a caller may lend
//   the other user's token as `other`, and then the attempt must succeed. `other` is proof-only:
//   the compiled code cannot see whether it was lent, so it must make a real attempt every time.
//   That true means taken is a convention: no spec checks it. A lock that uses false for taken
//   everywhere is the same lock and verifies too. The SKELETONs below use true for taken.
//   Memory model: sequentially consistent, and each atomic operation is one step. Safety only: no
//   claim that a user ever gets the lock while the other one is active, so an inc_many that stops
//   at its first refusal when `other` is None verifies too: make all n attempts.
//
// GUIDE
//   Entries R1–R9 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic_ghost::{AtomicBool, atomic_with_ghost};
use vstd::cell::CellId;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::thread::spawn;

verus! {

// Given: what the lock guards (Payload), the names of all the ghost objects (Ids), and what it
// means that a payload or a token belongs to them. MAXC bounds each user's count, so that the
// cell cannot overflow.
// BEGIN SPEC
pub spec const MAXC: int = 1_000_000;

pub type Token = GhostSingleton<nat>;

pub tracked struct Payload {
    pub perm: PointsTo<u64>,
    pub a: GhostVarAuth<int>,
    pub b: GhostVarAuth<int>,
}

pub ghost struct Ids {
    pub cell: CellId,
    pub a: Loc,
    pub b: Loc,
    pub users: Loc,
}

impl Ids {
    pub open spec fn payload_ok(self, p: Payload) -> bool {
        &&& p.perm.id() == self.cell
        &&& p.a.id() == self.a
        &&& p.b.id() == self.b
        &&& 0 <= p.a@ <= MAXC
        &&& 0 <= p.b@ <= MAXC
        &&& *p.perm.value() == p.a@ + p.b@
    }

    pub open spec fn token_ok(self, t: Token) -> bool {
        &&& t.id() == self.users
        &&& t@ < 2
    }

    // The id of user A's ghost variable (is_a) or of user B's (!is_a).
    pub open spec fn var_of(self, is_a: bool) -> Loc {
        if is_a { self.a } else { self.b }
    }
}
// END SPEC

/* SKELETON · lock_inv
  This predicate is all that a user knows when he takes the lock, and what he must make true again
  when he releases it. The roles of its parts, in words (the formulas are yours):
  1. One case for each value of locked.                                                        R1
  2. While the lock is free: which of the two Options is full, and that its content is what the
     next user needs. One of the given predicates of Ids says that.                            R1
  3. While it is taken: the same for the other Option. It is what unlock has to give back, and
     what makes a third token out of a refusal.                                            R1, R6
  You may also say that the remaining Option is None. That is true, but no function needs it. It
  changes one checkpoint of try_lock, which lists both outcomes.
  The errors for a wrong lock_inv appear in the functions below that use it.
  Checkpoints (try them on a copy with `tools/check-file <copy>`), with the other holes filled. These
  checkpoints, and those of the functions below, are for code without extra asserts in the ghost
  blocks. If you added some (R5), you may see "assertion failed" on them in place of errors that come
  after them.
  With the stub's true: "precondition not satisfied" where try_lock and unlock unwrap what they
  took out, and on the call of no_third_token. Also "postcondition not satisfied" on
  `r matches Ok(p) ==> …` in try_lock and on `l.ids@.token_ok(t@)` in unlock.
  If case 2 says only that the Option is Some: the same postcondition of try_lock. Two errors in
  unlock come with it, although unlock is right: "precondition not satisfied" where the token is
  unwrapped, and its postcondition. A stored payload for some unknown cell does not contradict
  yours, so unlock no longer knows that the lock was taken.
  If case 3 says only that the Option is Some: "precondition not satisfied" on the call of
  no_third_token, and the postcondition of unlock.
  With false: "precondition not satisfied" on AtomicBool::new in new_lock, and nothing else.
  With the two cases exchanged: that error too, and "Cannot show invariant holds at end of block"
  in try_lock and in unlock. In try_lock also "precondition not satisfied" where the payload is
  unwrapped and on the call of no_third_token.
*/
// BEGIN SPEC
pub open spec fn lock_inv(
    ids: Ids,
    locked: bool,
    payload: Option<Payload>,
    holder: Option<Token>,
) -> bool
// END SPEC
{
    if locked {
        &&& payload is None
        &&& holder matches Some(t) && ids.token_ok(t)
    } else {
        &&& payload matches Some(p) && ids.payload_ok(p)
        &&& holder is None
    }
}

// Given: the lock. The macro ties lock_inv to the atomic: it holds of locked and of the pair g stored
// with it, before and after every atomic operation. It is called by its full path, so that no macro
// of the same name defined elsewhere in this file can replace it.
// BEGIN SPEC
::vstd::prelude::struct_with_invariants!{
    pub struct SpinLock {
        pub locked: AtomicBool<_, (Option<Payload>, Option<Token>), _>,
        pub cell: PCell<u64>,
        pub ids: Ghost<Ids>,
    }

    pub open spec fn wf(&self) -> bool {
        predicate {
            self.cell.id() == self.ids@.cell
        }

        invariant on locked with (ids) is (v: bool, g: (Option<Payload>, Option<Token>)) {
            lock_inv(ids@, v, g.0, g.1)
        }
    }
}
// END SPEC

/* SKELETON · new_lock
  1. Make the parts: the cell with its permission (E098), one GhostVarAuth/GhostVar pair for each
     user, both 0 (R8), and two tokens from ONE authority over the empty set.             R3, R8
  2. Note all the ids in a `let ghost`, an Ids { … }.                                          R2
  3. Pack the permission and the two authorities into a Payload, and make the atomic: false, with
     the pair that lock_inv wants for a free lock. The constant is Ghost(ids), so the first
     argument of AtomicBool::new is Ghost(Ghost(ids)).                                         R2
  4. Return the lock, then the token and the ghost half of A, then those of B.
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With `true` as the start value, or a cell that starts at 1: "precondition not satisfied" on
  AtomicBool::new. With the same number for both tokens: the same error on the second insert. With
  a second authority for B's token: "postcondition not satisfied" on `r.0.ids@.token_ok(r.2.0@)`,
  with ✘ on the id. With Ghost(ids) as the first argument: E0308 "mismatched types" where the
  SpinLock is built.
*/
// BEGIN SPEC
fn new_lock() -> (r: (
    SpinLock,
    (Tracked<Token>, Tracked<GhostVar<int>>),
    (Tracked<Token>, Tracked<GhostVar<int>>),
))
    ensures
        r.0.wf(),
        r.0.ids@.token_ok(r.1.0@),
        r.1.1@.id() == r.0.ids@.var_of(true),
        r.1.1@@ == 0,
        r.0.ids@.token_ok(r.2.0@),
        r.2.1@.id() == r.0.ids@.var_of(false),
        r.2.1@@ == 0,
// END SPEC
{
    let (cell, Tracked(perm)) = PCell::new(0);
    let tracked (a, fa) = GhostVarAuth::<int>::new(0);
    let tracked (b, fb) = GhostVarAuth::<int>::new(0);
    let tracked (mut users, _none) = GhostSetAuth::<nat>::new(Set::empty());
    let tracked ta = users.insert(0);
    let tracked tb = users.insert(1);
    let ghost ids = Ids { cell: cell.id(), a: a.id(), b: b.id(), users: users.id() };
    let tracked p = Payload { perm, a, b };
    let locked = AtomicBool::new(Ghost(Ghost(ids)), false, Tracked((Some(p), None)));
    (
        SpinLock { locked, cell, ids: Ghost(ids) },
        (Tracked(ta), Tracked(fa)),
        (Tracked(tb), Tracked(fb)),
    )
}

/* SKELETON · try_lock
  1. Two tracked Options before the atomic step: one that holds the user's token, and an empty one
     for the payload.                                                                          R5
  2. One atomic_with_ghost! around a compare_exchange that turns false into true, with
     `returning res;`.                                                                         R4
  3. In its ghost block, when res is Ok: exchange each Option with the matching part of g. Then the
     payload is ours, and the lock keeps our token.                                            R5
  4. When res is Err but `other` was lent: that cannot be. The lock keeps a token, and with ours and
     the lent one that makes three. Call no_third_token with them; what it consumes there does not
     matter.                                                                                   R6
     Its body (milestone): each pair of the three has different numbers, all below 2.          R3
  5. After the block: match on res, and unwrap the Option that is full in that case.       R4, R5
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without the exchange of the payload: "precondition not satisfied" where it is unwrapped. A second
  error comes with it. If your lock_inv says that the payload is None while the lock is taken, it is
  "Cannot show invariant holds at end of block". If not, it is "postcondition not satisfied" on
  `r matches Ok(p) ==> …`. Without the exchange of the token: "Cannot show invariant holds at end of
  block" alone. Without step 4: "postcondition not satisfied" on `other is Some ==> r is Ok`. With
  step 4 for every refusal, lent or not: "precondition not satisfied" on the call of
  no_third_token. With a load() and then a store(true) in place of step 2: "precondition not
  satisfied" where the payload is unwrapped, and "postcondition not satisfied" on
  `r matches Ok(p) ==> …` (another user may take the lock in between). In no_third_token, without
  any one of the three pairs: "postcondition not satisfied" on `false`.
*/
// BEGIN SPEC
fn try_lock(
    l: &SpinLock,
    Tracked(me): Tracked<Token>,
    Tracked(other): Tracked<Option<&Token>>,
) -> (r: Result<Tracked<Payload>, Tracked<Token>>)
    requires
        l.wf(),
        l.ids@.token_ok(me),
        other matches Some(o) ==> l.ids@.token_ok(*o),
    ensures
        r matches Ok(p) ==> l.ids@.payload_ok(p@),
        r matches Err(t) ==> t@ == me,
        other is Some ==> r is Ok,
// END SPEC
{
    let tracked mut mine = Some(me);
    let tracked mut got: Option<Payload> = None;
    let res = atomic_with_ghost!(&l.locked => compare_exchange(false, true); returning res; ghost g => {
        if res is Ok {
            tracked_swap(&mut g.0, &mut got);
            tracked_swap(&mut g.1, &mut mine);
        } else if other is Some {
            // WHY: a refusal means that the lock keeps a token: a third one, next to me and other.
            no_third_token(l.ids@, mine.tracked_take(), other.tracked_unwrap(), g.1.tracked_take());
        }
    });
    match res {
        Ok(_) => Ok(Tracked(got.tracked_unwrap())),
        Err(_) => Err(Tracked(mine.tracked_unwrap())),
    }
}

/* SKELETON · unlock
  1. An empty tracked Option for the token that comes back.                                    R5
  2. One atomic_with_ghost! around store(false).                                               R7
  3. In its ghost block, first show that the lock was taken: if a payload were still in g, there
     would be two permissions for one cell. Then the other case of lock_inv holds, and the token
     is there.                                                                                 R7
  4. Put p into g, and take the token out.                                                 R5, R7
  5. Return the token.
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 3: "precondition not satisfied" where the token is unwrapped, and "postcondition not
  satisfied" on `l.ids@.token_ok(t@)`. Without p put into g: "Cannot show invariant holds at end of
  block". With store(true): the same error. With step 3 after step 4: E0382 "borrow of moved
  value: `p`".
*/
// BEGIN SPEC
fn unlock(l: &SpinLock, Tracked(p): Tracked<Payload>) -> (t: Tracked<Token>)
    requires
        l.wf(),
        l.ids@.payload_ok(p),
    ensures
        l.ids@.token_ok(t@),
// END SPEC
{
    let tracked mut p = p;
    let tracked mut back: Option<Token> = None;
    atomic_with_ghost!(&l.locked => store(false); ghost g => {
        if g.0 is Some {
            // WHY: the lock was not free: p is the only permission for the cell.
            p.perm.is_exclusive(&g.0.tracked_borrow().perm);
        }
        g.0 = Some(p);
        tracked_swap(&mut g.1, &mut back);
    });
    Tracked(back.tracked_unwrap())
}

/* SKELETON · try_inc
  1. try_lock with me and other. On Err, nothing happened: return the token and f as they are. W1
  2. On Ok, open the payload into a tracked variable (W1) and do the critical section, the milestone
     bump. Its body: read the cell, write the value plus 1, and move your own ghost count by 1. Its
     authority is p.a or p.b, depending on is_a: an ordinary `if` in a `proof { }` block.      R8
  3. unlock, and return true with the token and the changed half. A forgotten unlock cannot verify
     here: after a successful try_lock, no other function gives a token of this lock back.     W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without bump: "postcondition not satisfied" on `r.0 ==> r.2@@ == f@ + 1`. With None in place of
  other: the same on `other is Some ==> r.0`. With `Tracked(me)` returned and no unlock: E0382 "use
  of moved value: `me`". With bump after unlock: E0382 "borrow of moved value: `p`". In bump,
  without the write (this is the lost update): "postcondition not satisfied" on
  `l.ids@.payload_ok(*final(p))`, with ✘ on the sum. Without the update: the same, and on
  `final(f)@ == old(f)@ + 1`. With p.a in both cases: "precondition not satisfied" on the update.
*/
// BEGIN SPEC
fn try_inc(
    l: &SpinLock,
    is_a: bool,
    Tracked(me): Tracked<Token>,
    Tracked(other): Tracked<Option<&Token>>,
    Tracked(f): Tracked<GhostVar<int>>,
) -> (r: (bool, Tracked<Token>, Tracked<GhostVar<int>>))
    requires
        l.wf(),
        l.ids@.token_ok(me),
        other matches Some(o) ==> l.ids@.token_ok(*o),
        f.id() == l.ids@.var_of(is_a),
        f@ < MAXC,
    ensures
        l.ids@.token_ok(r.1@),
        r.2@.id() == f.id(),
        r.0 ==> r.2@@ == f@ + 1,
        !r.0 ==> r.2@@ == f@,
        other is Some ==> r.0,
// END SPEC
{
    match try_lock(l, Tracked(me), Tracked(other)) {
        Ok(p) => {
            let tracked mut p = p.get();
            let tracked mut f = f;
            bump(l, is_a, Tracked(&mut p), Tracked(&mut f));
            let t = unlock(l, Tracked(p));
            (true, t, Tracked(f))
        },
        Err(t) => (false, t, Tracked(f)),
    }
}

/* SKELETON · inc_many
  1. Exec variables for what goes round: the token and the ghost half, each as a Tracked<..>, and a
     u64 that counts the successes.                                                            R9
  2. for i in 0..n: call try_inc, store back what it returns, and count if it said true. Make all n
     attempts, also after a refusal.                                                           R9
  3. Invariants. Restated from the requires: the lock, other, f's id, and the bound on f@ + n (f is
     still the half as it was passed in). About the token and the half in the variables: what
     try_inc requires of them, and the half's value in terms of f@ and the successes. About the
     successes: at most i, and exactly i when other was lent.                                  R9
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without any one of the restated facts: "precondition not satisfied" on the call of try_inc.
  Without the token's invariant or either one of the half's: the same, and "postcondition not
  satisfied" on the ensures that says the same of the result. Without "at most i": that precondition,
  "possible arithmetic underflow/overflow" on the count, and "postcondition not satisfied" on
  `r.0 <= n`. Without "exactly i": "postcondition not satisfied" on `other is Some ==> r.0 == n`.
  Without storing the half back: E0382 "use of moved value". A loop that stops at the first refusal
  can verify: no checkpoint catches it.
*/
// BEGIN SPEC
fn inc_many(
    l: &SpinLock,
    is_a: bool,
    Tracked(me): Tracked<Token>,
    Tracked(other): Tracked<Option<&Token>>,
    Tracked(f): Tracked<GhostVar<int>>,
    n: u64,
) -> (r: (u64, Tracked<Token>, Tracked<GhostVar<int>>))
    requires
        l.wf(),
        l.ids@.token_ok(me),
        other matches Some(o) ==> l.ids@.token_ok(*o),
        f.id() == l.ids@.var_of(is_a),
        f@ + n <= MAXC,
    ensures
        r.0 <= n,
        l.ids@.token_ok(r.1@),
        r.2@.id() == f.id(),
        r.2@@ == f@ + r.0,
        other is Some ==> r.0 == n,
// END SPEC
{
    let mut t = Tracked(me);
    let mut g = Tracked(f);
    let mut s: u64 = 0;
    for i in 0..n
        invariant
            l.wf(),
            other matches Some(o) ==> l.ids@.token_ok(*o),
            f.id() == l.ids@.var_of(is_a),
            f@ + n <= MAXC,
            l.ids@.token_ok(t@),
            g@.id() == f.id(),
            g@@ == f@ + s,
            s <= i,
            other is Some ==> s == i,
    {
        let (ok, t2, g2) = try_inc(l, is_a, t, Tracked(other), g);
        t = t2;
        g = g2;
        if ok {
            s = s + 1;
        }
    }
    (s, t, g)
}

/* SKELETON · read_total
  1. try_lock with me, and other lent as Some: it cannot be refused, so the Err arm is
     unreached().                                                                          R6, W2
  2. Read the cell under the payload's permission, and tie both authorities to fa and fb, the halves
     of the caller. payload_ok gives the rest.                                                   R8
  3. unlock, and return the number with the token.                                             W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With None in place of Some(other): "precondition not satisfied" on unreached(), and "postcondition
  not satisfied" on `r.0 == fa@ + fb@`. Without either of the two agrees: that postcondition alone.
  With fa and fb exchanged: "precondition not satisfied" on both agrees. Outside `proof { }`:
  "cannot call function `…::agree` with mode proof".
*/
// BEGIN SPEC
fn read_total(
    l: &SpinLock,
    Tracked(me): Tracked<Token>,
    Tracked(other): Tracked<&Token>,
    Tracked(fa): Tracked<&GhostVar<int>>,
    Tracked(fb): Tracked<&GhostVar<int>>,
) -> (r: (u64, Tracked<Token>))
    requires
        l.wf(),
        l.ids@.token_ok(me),
        l.ids@.token_ok(*other),
        fa.id() == l.ids@.var_of(true),
        fb.id() == l.ids@.var_of(false),
    ensures
        r.0 == fa@ + fb@,
        l.ids@.token_ok(r.1@),
// END SPEC
{
    match try_lock(l, Tracked(me), Tracked(Some(other))) {
        Ok(p) => {
            let Tracked(p) = p;
            let x = l.cell.read(Tracked(&p.perm));
            proof {
                p.a.agree(fa);
                p.b.agree(fb);
            }
            (x, unlock(l, Tracked(p)))
        },
        Err(_) => unreached(),
    }
}

// MILESTONE (optional: change or delete)
// Three tokens of one lock cannot exist: their values would be three different numbers below 2.
// (R3: disjoint. For the branch of try_lock that must not happen.)
proof fn no_third_token(ids: Ids, tracked x: Token, tracked y: &Token, tracked z: Token)
    requires
        ids.token_ok(x),
        ids.token_ok(*y),
        ids.token_ok(z),
    ensures
        false,
{
    let tracked mut x = x;
    let tracked mut z = z;
    x.disjoint(y);
    x.disjoint(&z);
    z.disjoint(y);
}

// MILESTONE (optional: change or delete)
// The critical section of an increment: the holder of the payload adds 1 to the cell and 1 to his own
// ghost count, and the payload is again as the lock wants it. (R8. For try_inc.)
fn bump(
    l: &SpinLock,
    is_a: bool,
    Tracked(p): Tracked<&mut Payload>,
    Tracked(f): Tracked<&mut GhostVar<int>>,
)
    requires
        l.wf(),
        l.ids@.payload_ok(*old(p)),
        old(f).id() == l.ids@.var_of(is_a),
        old(f)@ < MAXC,
    ensures
        l.ids@.payload_ok(*final(p)),
        final(f).id() == old(f).id(),
        final(f)@ == old(f)@ + 1,
{
    proof {
        if is_a {
            p.a.update(f, f@ + 1);
        } else {
            p.b.update(f, f@ + 1);
        }
    }
    let x = l.cell.read(Tracked(&p.perm));
    l.cell.write(Tracked(&mut p.perm), x + 1);
}

// Given: the whole program. A increments once while he can still show both tokens, so that attempt
// cannot be refused. Then B's token and ghost half move to a new thread, and both users make n
// attempts at the same time. sa and sb count the successful ones. After the join this thread has
// both tokens again and reads the cell: no increment is missing. None means that the thread
// failed, and then B's token and half are lost.
// BEGIN SPEC
fn two_users(n: u64) -> (r: Option<(u64, u64, u64)>)
    requires
        n < MAXC,
    ensures
        r matches Some((total, sa, sb)) ==> total == 1 + sa + sb,
{
    let (lock, (Tracked(ta), Tracked(fa)), (Tracked(tb), Tracked(fb))) = new_lock();
    let (_, Tracked(ta), Tracked(fa)) =
        try_inc(&lock, true, Tracked(ta), Tracked(Some(&tb)), Tracked(fa));
    let l = Arc::new(lock);
    let l2 = l.clone();
    let ghost ids = l.ids@;
    let h = spawn(
        move || -> (t: (u64, Tracked<Token>, Tracked<GhostVar<int>>))
            ensures
                ids.token_ok(t.1@),
                t.2@.id() == ids.var_of(false),
                t.2@@ == t.0,
        { inc_many(&l2, false, Tracked(tb), Tracked(None), Tracked(fb), n) },
    );
    let (sa, Tracked(ta), Tracked(fa)) =
        inc_many(&l, true, Tracked(ta), Tracked(None), Tracked(fa), n);
    match h.join() {
        Ok(t) => {
            let (sb, Tracked(tb), Tracked(fb)) = t;
            let (total, _) = read_total(&l, Tracked(ta), Tracked(&tb), Tracked(&fa), Tracked(&fb));
            Some((total, sa, sb))
        },
        Err(_) => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the two things that change owner. While the lock is free it keeps the payload; while it is
    taken it keeps the holder's token. lock_inv says exactly this, with one case for each value of
    locked (R1). Each atomic step exchanges one for the other (R5).
H2. try_lock: compare_exchange, two exchanges on Ok, and on Err with a lent token the contradiction
    of three tokens below 2 (R3, R6). unlock: a second permission for the same cell cannot exist
    (R7), so the token is there. bump: update your own pair, and write the cell (R8). inc_many: the
    invariant says of the variables what try_inc requires, plus g@@ == f@ + s (R9). read_total:
    an attempt with other lent, two agrees, and unreached() in the Err arm (W2).
H3. lock_inv:   if locked { holder matches Some(t) && ids.token_ok(t) }
                else { payload matches Some(p) && ids.payload_ok(p) }
    try_lock, the refusal with a lent token:
                no_third_token(l.ids@, mine.tracked_take(), other.tracked_unwrap(), g.1.tracked_take());
    unlock, before anything else in the block:
                if g.0 is Some { p.perm.is_exclusive(&g.0.tracked_borrow().perm); }
    bump, for user A: p.a.update(f, f@ + 1);
    no_third_token, one pair of three (after `let tracked mut x = x;`): x.disjoint(y);
*/
