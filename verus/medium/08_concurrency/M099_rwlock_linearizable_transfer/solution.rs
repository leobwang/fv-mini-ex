// M099 | Linearizable transfer under one big lock | 10-15 min | RwLock/RwLockPredicate, ghost authority stored in the lock, agree/append inside the critical section, append-only history, linearizable spec
// GOAL
//   Two bank accounts a and b (u64 balances) sit behind one lock, a vstd RwLock (one writer, or
//   several readers, at a time). A ghost HISTORY records the balances: a list of pairs (a, b),
//   oldest first. The module `history` below is given and proved, and its append, which adds one
//   pair at the end, is the only way to change a history. A history has two halves with equal
//   values and one id (a Loc, vstd's name for one ghost resource): the authority auth is stored
//   inside the lock, and the caller holds the other half, called view. view@ is the list, and
//   view.now() is its last pair, the current balances. The lock's predicate Bank says what holds
//   of the stored Accounts whenever nobody is writing: a + b == total, total fits in u64, and
//   (a, b) is the last pair of the history with id `id`.
//   Implement open_bank (make the lock and its view), balances (read both accounts) and transfer
//   (move amt from a to b if a has enough). transfer must be LINEARIZABLE: the whole call takes
//   effect at one instant between its call and its return. Its ensures force that: a successful
//   call adds exactly one pair to view@ and a refused call adds none, so every other thread that
//   takes the lock finds the old balances or the new ones, never a state in between.
//   The owner of view is the only client that can change the balances. Memory model: sequentially
//   consistent. Safety only: Verus does not check that you release the lock, or that a call
//   returns, so a transfer that keeps the lock forever verifies too. Release it on every path.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::rwlock::{RwLock, RwLockPredicate};

verus! {

// BEGIN SPEC
// The ghost history of the balances: a list of pairs (a, b), oldest first. Like a ghost variable it
// has two halves with equal values, the authority HistoryAuth and the caller's half History. x@ is
// the whole list and x.now() its last pair. The fields are private to this module, so outside it the
// proof fns start, agree and append are the only way to make, compare or change a history. It is
// never empty: start gives it its first pair, and append adds one pair at the end.
pub mod history {
    use vstd::prelude::*;
    use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
    use vstd::resource::Loc;

    pub tracked struct HistoryAuth {
        half: GhostVarAuth<Seq<(int, int)>>,
    }

    pub tracked struct History {
        half: GhostVar<Seq<(int, int)>>,
    }

    impl History {
        pub closed spec fn id(self) -> Loc {
            self.half.id()
        }

        pub closed spec fn view(self) -> Seq<(int, int)> {
            self.half@
        }

        pub open spec fn now(self) -> (int, int) {
            self@.last()
        }
    }

    impl HistoryAuth {
        pub closed spec fn id(self) -> Loc {
            self.half.id()
        }

        pub closed spec fn view(self) -> Seq<(int, int)> {
            self.half@
        }

        pub open spec fn now(self) -> (int, int) {
            self@.last()
        }

        pub proof fn start(first: (int, int)) -> (tracked r: (HistoryAuth, History))
            ensures
                r.0.id() == r.1.id(),
                r.0@ == seq![first],
                r.1@ == seq![first],
        {
            let tracked (auth, frag) = GhostVarAuth::new(seq![first]);
            (HistoryAuth { half: auth }, History { half: frag })
        }

        pub proof fn agree(tracked &self, tracked h: &History)
            requires
                self.id() == h.id(),
            ensures
                self@ == h@,
        {
            self.half.agree(&h.half);
        }

        pub proof fn append(tracked &mut self, tracked h: &mut History, next: (int, int))
            requires
                old(self).id() == old(h).id(),
            ensures
                final(self).id() == old(self).id(),
                final(h).id() == old(h).id(),
                old(self)@ == old(h)@,
                final(self)@ == old(h)@.push(next),
                final(h)@ == old(h)@.push(next),
        {
            self.half.agree(&h.half);
            let ghost longer = h@.push(next);
            self.half.update(&mut h.half, longer);
        }
    }
}

use history::{History, HistoryAuth};

// What the lock stores.
pub struct Accounts {
    pub a: u64,
    pub b: u64,
    pub auth: Tracked<HistoryAuth>,
}

// The lock's predicate: inv(v) holds of the stored v whenever nobody is writing.
pub struct Bank {
    pub id: Loc,
    pub total: int,
}

impl RwLockPredicate<Accounts> for Bank {
    open spec fn inv(self, v: Accounts) -> bool {
        &&& v.auth@.id() == self.id
        &&& v.auth@.now() == (v.a as int, v.b as int)
        &&& v.a + v.b == self.total
        &&& self.total <= u64::MAX
    }
}
// END SPEC

/* SKELETON · open_bank
  1. Make both halves of a fresh history with one `let tracked`. Its first pair is the opening
     balances, as ints.                                                                        W1
  2. Make the lock: RwLock::new takes the Accounts to store (with the authority wrapped as
     Tracked(..)) and the predicate value, wrapped as Ghost(Bank { .. }). Pick id and total so
     that inv holds of the Accounts you store.                                                 R1
  3. Return the lock, and the other half wrapped as Tracked(..).                               W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With the view taken from a second call of HistoryAuth::start: "precondition not satisfied" at
  RwLock::new when the Bank uses the view's id. With total: 0: the same error, and
  "postcondition not satisfied" on `r.0.pred().total == a + b`. With the first pair (0, 0): the
  same error at RwLock::new, and "postcondition not satisfied" on the `r.1@@ == seq![..]` clause.
*/
// BEGIN SPEC
fn open_bank(a: u64, b: u64) -> (r: (RwLock<Accounts, Bank>, Tracked<History>))
    requires
        a + b <= u64::MAX,
    ensures
        r.0.pred().total == a + b,
        r.0.pred().id == r.1@.id(),
        r.1@@ == seq![(a as int, b as int)],
// END SPEC
{
    let tracked (auth, view) = HistoryAuth::start((a as int, b as int));
    let l = RwLock::new(Accounts { a, b, auth: Tracked(auth) }, Ghost(Bank { id: view.id(), total: a + b }));
    (l, Tracked(view))
}

/* SKELETON · balances
  1. Take the lock for reading and borrow the stored Accounts.                                 R3
  2. In a `proof { }` block, make the stored authority agree with view. With inv, this ties the
     last pair of view@ to the two exec numbers.                                               R4
  3. Copy both numbers out, release the lock, return the pair.                                 R3
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without the agree: "postcondition not satisfied" on the ensures, with ✘ on both components.
  Releasing before the numbers are copied: E0505 "cannot move out of `h` because it is borrowed"
  (h is the read handle).
*/
// BEGIN SPEC
fn balances(l: &RwLock<Accounts, Bank>, Tracked(view): Tracked<&History>) -> (r: (u64, u64))
    requires
        view.id() == l.pred().id,
    ensures
        view.now() == (r.0 as int, r.1 as int),
// END SPEC
{
    let h = l.acquire_read();
    let v = h.borrow();
    proof { v.auth.borrow().agree(view); }
    let r = (v.a, v.b);
    h.release_read();
    r
}

/* SKELETON · transfer
  1. Take the lock for writing: you get the stored Accounts by value, and a handle.            R2
  2. The result must say whether the last pair of view@ has enough in a, but the code can only
     test the exec number. Make the authority agree with view first: on the path that changes
     nothing, no other step relates the two.                                                   R4
  3. Test whether a has enough. If it does:
       append the new balances to the history, once, in a `proof { }` block;                   R5
       write both exec balances to match. If the append comes first, its pair is written with
       the old v.a and v.b; if it comes last, with the new ones.                           R5, W2
     No overflow check is needed: inv bounds a + b, and amt <= a.                              R2
  4. On both paths, put the Accounts back with release_write, and return the test's result.    R2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without the agree: "postcondition not satisfied" on `ok == (old(view).now().0 >= amt)`.
  Without the append: "precondition not satisfied" at release_write, and "postcondition not
  satisfied" on the `ok ==>` clause. Without the exec writes, or without the one to b:
  "precondition not satisfied" at release_write. To see which part of inv fails there, write
  `assert(l.pred().inv(v));` just above it (v is your Accounts; R5).
  Moving the money in two critical sections, with an append in each: "postcondition not
  satisfied" on the `ok ==>` clause, because the history got two new pairs.
  Without release_write: it still verifies, but the next call would wait forever. No checkpoint
  can catch this one: look for release_write on every path yourself.
*/
// BEGIN SPEC
fn transfer(
    l: &RwLock<Accounts, Bank>,
    amt: u64,
    Tracked(view): Tracked<&mut History>,
) -> (ok: bool)
    requires
        old(view).id() == l.pred().id,
    ensures
        final(view).id() == old(view).id(),
        ok == (old(view).now().0 >= amt),
        ok ==> final(view)@ == old(view)@.push((old(view).now().0 - amt, old(view).now().1 + amt)),
        !ok ==> final(view)@ == old(view)@,
// END SPEC
{
    let (mut v, h) = l.acquire_write();
    proof { v.auth.borrow().agree(view); }
    let ok = v.a >= amt;
    if ok {
        proof { v.auth.borrow_mut().append(view, (v.a - amt, v.b + amt)); }
        v.a = v.a - amt;
        v.b = v.b + amt;
    }
    h.release_write(v);
    ok
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The caller's view and the stored authority are two halves of one history. While you hold the
    lock you have the authority, so you can compare it with view (agree, R4) or add a pair to both
    halves (append, R5). inv ties the last pair to the exec numbers.
H2. open_bank: one HistoryAuth::start, the authority into the lock, its id and a + b into the Bank
    (W1). balances: acquire_read, borrow, agree, copy, release_read (R3, R4). transfer:
    acquire_write, agree, test; in the `if`, append the new pair and write both numbers (R5);
    release_write after the `if`, on both paths (R2).
H3. open_bank:  RwLock::new(Accounts { a, b, auth: Tracked(auth) }, Ghost(Bank { id: view.id(), total: a + b }))
    balances:   let v = h.borrow();  proof { v.auth.borrow().agree(view); }
    transfer:   let (mut v, h) = l.acquire_write();  proof { v.auth.borrow().agree(view); }
                in the `if`: proof { v.auth.borrow_mut().append(view, (v.a - amt, v.b + amt)); }
*/
