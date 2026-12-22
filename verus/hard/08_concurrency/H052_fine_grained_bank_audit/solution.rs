// H052 | Fine-grained bank: a concurrent audit sees the total | 1-1.5 h | one RwLock per object, AtomicInvariant opened in a ghost-only block, two locks held at once, GhostVar reservations, finding an invariant, ghost step as a proof fn
// GOAL
//   Two bank accounts a and b (u64 balances), each behind its own vstd RwLock (one writer, or several
//   readers, at a time). Transfers move money from a to b while an audit adds the two balances up.
//   The audit must always return the exact total: never a sum in which some money is missing or
//   counted twice. No lock can state a fact about both balances, so ghost state ties them together.
//   A ghost variable has two halves with equal values x@ and the same id (a Loc, vstd's name for one
//   ghost resource): the authority GhostVarAuth<int> and the other half GhostVar<int>. Changing it
//   takes both. For each balance, the authority is stored in the account's lock (AccountInv: it
//   equals bal), and the other half in the LEDGER, an AtomicInvariant: a ghost box shared by all
//   threads, whose content (LedgerState) satisfies Ledger::inv whenever no thread is inside it.
//   Two threads, number 0 and 1, make the transfers. Each has a BUDGET, one more ghost variable: what
//   the thread may still move out of a. The thread owns its other half, the ledger the authority. The
//   opening balance of a is reserve + (budget 0) + (budget 1), and the reserve is never moved. The
//   box's constant (LedgerKey) holds the ids and the two fixed numbers total and reserve.
//   Write books, the rule that ties the six numbers together at every moment. Then implement
//   open_bank, transfer (move amt from a to b and lower the caller's budget by amt; it never fails,
//   and nothing is tested at run time), audit and balance_a (whoever knows both budgets knows a's
//   balance exactly). busy_day is given: three threads, and an audit during the transfers.
//   Memory model: sequentially consistent. Safety only: a function that waits forever satisfies every
//   spec, so code that keeps a lock, or takes a lock it already holds, can verify. Take a before b
//   everywhere (in opposite orders two threads can wait for each other), and release both.
//   A transfer done as two smaller ones verifies too, and is harmless: the total is right in between.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::thread::spawn;

verus! {

/* SKELETON · books
  a and b are the two balances, bud0 and bud1 what the two threads may still move. You may only
  use what the functions below can keep true. Collect what each of them needs from it:         R6
  1. audit returns total: what does that say about a and b?
  2. audit adds two u64 numbers, and transfer adds amt to b: which bound rules out an overflow?
     It cannot come from the locks.
  3. balance_a returns reserve + (budget 0) + (budget 1), exactly.
  4. transfer subtracts amt from a without a test. The caller knows only that ITS OWN budget
     covers amt. What must be true of all the other parts of a, so that a covers amt too?      R4
  The errors for a wrong rule appear in the functions below that use it.
  Checkpoints (try them on a copy with `tools/check-file <copy>`), with the other holes filled.
  Without the equation of role 1: "postcondition not satisfied" on `xa@ + xb@ == k.total`
  (balances_add_up) and on `old(xa)@ + old(xb)@ <= u64::MAX` (move_money). Without the bound of
  role 2: the same error on `k.total <= u64::MAX` and on that move_money clause. Without the
  equation of role 3: on `amt <= old(xa)@` (move_money) and on the ensures of balance_a; with
  `>=` in place of its `==`: on balance_a alone. If any one part of role 4 is missing: on
  `amt <= old(xa)@` alone. With a >= 0 in place of role 4: on that clause, and on
  `Ledger::inv(k, *final(st))` with ✘ on your a >= 0. With a rule that cannot hold, such as
  false: "precondition not satisfied" at AtomicInvariant::new in open_bank.
*/
// BEGIN SPEC
pub open spec fn books(
    total: int,
    reserve: int,
    a: int,
    b: int,
    bud0: int,
    bud1: int,
) -> bool
// END SPEC
{
    &&& a + b == total
    &&& total <= u64::MAX
    &&& a == reserve + bud0 + bud1
    // WHY: a thread knows only its own budget. a covers it because no other part is negative.
    &&& reserve >= 0
    &&& bud0 >= 0
    &&& bud1 >= 0
}

// BEGIN SPEC
// What each account's lock stores: the balance, and the authority of the balance's ghost variable.
pub struct Account {
    pub bal: u64,
    pub auth: Tracked<GhostVarAuth<int>>,
}

// The lock's predicate: inv(v) holds of the stored v whenever nobody is writing.
pub struct AccountInv {
    pub id: Loc,
}

impl RwLockPredicate<Account> for AccountInv {
    open spec fn inv(self, v: Account) -> bool {
        &&& v.auth@.id() == self.id
        &&& v.auth@@ == v.bal
    }
}

// The ledger's constant: the ids of the four ghost variables, and the two numbers that never change.
pub ghost struct LedgerKey {
    pub id_a: Loc,
    pub id_b: Loc,
    pub id0: Loc,
    pub id1: Loc,
    pub total: int,
    pub reserve: int,
}

// The ledger's content: the other halves of the two balances, and the authorities of the two budgets.
pub tracked struct LedgerState {
    pub tracked a: GhostVar<int>,
    pub tracked b: GhostVar<int>,
    pub tracked bud0: GhostVarAuth<int>,
    pub tracked bud1: GhostVarAuth<int>,
}

pub struct Ledger;

impl InvariantPredicate<LedgerKey, LedgerState> for Ledger {
    open spec fn inv(k: LedgerKey, st: LedgerState) -> bool {
        &&& st.a.id() == k.id_a
        &&& st.b.id() == k.id_b
        &&& st.bud0.id() == k.id0
        &&& st.bud1.id() == k.id1
        &&& books(k.total, k.reserve, st.a@, st.b@, st.bud0@, st.bud1@)
    }
}

pub struct SplitBank {
    pub a: RwLock<Account, AccountInv>,
    pub b: RwLock<Account, AccountInv>,
    pub ledger: Tracked<AtomicInvariant<LedgerKey, LedgerState, Ledger>>,
}

impl SplitBank {
    pub open spec fn key(&self) -> LedgerKey {
        self.ledger@.constant()
    }

    // The locks and the ledger speak about the same two ghost variables.
    pub open spec fn wf(&self) -> bool {
        self.a.pred().id == self.key().id_a && self.b.pred().id == self.key().id_b
    }

    // The id of the budget of thread `who`, 0 or 1.
    pub open spec fn budget_id(&self, who: int) -> Loc {
        if who == 0 { self.key().id0 } else { self.key().id1 }
    }
}
// END SPEC

/* SKELETON · balances_add_up (MILESTONE, for audit)
  xa and xb are the authorities from the two locks, st the ledger's content.
  1. Tie each authority to its other half in st. Then Ledger::inv speaks about xa@ and xb@.    R2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With only one of the two: "postcondition not satisfied" on `xa@ + xb@ == k.total`.
*/
// MILESTONE (optional: change or delete)
proof fn balances_add_up(
    k: LedgerKey,
    tracked st: &LedgerState,
    tracked xa: &GhostVarAuth<int>,
    tracked xb: &GhostVarAuth<int>,
)
    requires
        Ledger::inv(k, *st),
        xa.id() == k.id_a,
        xb.id() == k.id_b,
    ensures
        xa@ + xb@ == k.total,
        k.total <= u64::MAX,
{
    xa.agree(&st.a);
    xb.agree(&st.b);
}

/* SKELETON · move_money (MILESTONE, for transfer)
  The whole ghost step of a transfer. Three of the four ghost variables change.                R5
  1. The caller's budget goes down by amt. Its authority is st.bud0 or st.bud1, depending on
     who, and an ordinary `if` works in a proof fn.                                            R4
  2. a's balance goes down by amt and b's up by amt, both halves each.                         R3
  The last two ensures are about the OLD balances. The exec code of transfer needs them.       R5
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without the budget's step: "postcondition not satisfied" on `Ledger::inv(k, *final(st))` and on
  the `final(budget)@ == …` clause, with ✘ on your equation for a. Without a's or b's step: the
  same error on the first clause and on that balance's own, with ✘ on your equation for the sum.
  With st.bud0 in both cases: "precondition not satisfied" on the second use (wrong id).
*/
// MILESTONE (optional: change or delete)
proof fn move_money(
    k: LedgerKey,
    tracked st: &mut LedgerState,
    tracked xa: &mut GhostVarAuth<int>,
    tracked xb: &mut GhostVarAuth<int>,
    tracked budget: &mut GhostVar<int>,
    who: int,
    amt: int,
)
    requires
        Ledger::inv(k, *old(st)),
        old(xa).id() == k.id_a,
        old(xb).id() == k.id_b,
        old(budget).id() == if who == 0 { k.id0 } else { k.id1 },
        0 <= amt <= old(budget)@,
    ensures
        Ledger::inv(k, *final(st)),
        final(xa).id() == old(xa).id(),
        final(xb).id() == old(xb).id(),
        final(budget).id() == old(budget).id(),
        final(xa)@ == old(xa)@ - amt,
        final(xb)@ == old(xb)@ + amt,
        final(budget)@ == old(budget)@ - amt,
        amt <= old(xa)@,
        old(xa)@ + old(xb)@ <= u64::MAX,
{
    // WHY: no agree is needed. update also says that the two halves had the same old value.
    if who == 0 {
        st.bud0.update(budget, budget@ - amt);
    } else {
        st.bud1.update(budget, budget@ - amt);
    }
    xa.update(&mut st.a, xa@ - amt);
    xb.update(&mut st.b, xb@ + amt);
}

/* SKELETON · open_bank
  1. Make four ghost variables, one `let tracked` each: two for the balances (as ints), two for
     the budgets.                                                                              W1
  2. Choose the ledger's constant (a LedgerKey, `let ghost`): four ids, and the two numbers
     that the ensures ask for.                                                                 W1
  3. Put the right half of each variable into a LedgerState (`let tracked`), and make the
     AtomicInvariant from the constant, the content and a namespace (any int, say 52).         W1
  4. Make the two locks, each with its balance, its authority, and a predicate value with the
     id of its ghost variable. Return the SplitBank and the two budget halves.                 W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With total: 0 or reserve: 0: "postcondition not satisfied" on its clause, and "precondition not
  satisfied" at AtomicInvariant::new. To see which part fails there, write
  `assert(Ledger::inv(k, st));` just above it (k is your constant, st your content). That assert
  is then the ONLY error: after a failed assert Verus goes on as if it were true, which hides the
  other two. They are not fixed, and come back when you delete the assert.
  With b's id in a's lock: "precondition not satisfied" at that RwLock::new, and "postcondition
  not satisfied" on `r.0.wf()`. With the two budget halves returned in the wrong order:
  "postcondition not satisfied" on the clauses about r.1. With a0 not cast: E0308 "expected
  `GhostVar<int>`, found `GhostVar<u64>`" at the LedgerState, and the same for
  GhostVarAuth at the RwLock::new of a.
*/
// BEGIN SPEC
fn open_bank(
    a0: u64,
    b0: u64,
    Ghost(reserve): Ghost<int>,
    Ghost(bud0): Ghost<int>,
    Ghost(bud1): Ghost<int>,
) -> (r: (SplitBank, Tracked<GhostVar<int>>, Tracked<GhostVar<int>>))
    requires
        a0 + b0 <= u64::MAX,
        a0 == reserve + bud0 + bud1,
        reserve >= 0,
        bud0 >= 0,
        bud1 >= 0,
    ensures
        r.0.wf(),
        r.0.key().total == a0 + b0,
        r.0.key().reserve == reserve,
        r.1@.id() == r.0.budget_id(0),
        r.1@@ == bud0,
        r.2@.id() == r.0.budget_id(1),
        r.2@@ == bud1,
// END SPEC
{
    let tracked (xa, a) = GhostVarAuth::new(a0 as int);
    let tracked (xb, b) = GhostVarAuth::new(b0 as int);
    let tracked (x0, f0) = GhostVarAuth::new(bud0);
    let tracked (x1, f1) = GhostVarAuth::new(bud1);
    let ghost k = LedgerKey {
        id_a: a.id(),
        id_b: b.id(),
        id0: f0.id(),
        id1: f1.id(),
        total: a0 + b0,
        reserve,
    };
    let tracked st = LedgerState { a, b, bud0: x0, bud1: x1 };
    let tracked ledger = AtomicInvariant::new(k, st, 52);
    let la = RwLock::new(Account { bal: a0, auth: Tracked(xa) }, Ghost(AccountInv { id: k.id_a }));
    let lb = RwLock::new(Account { bal: b0, auth: Tracked(xb) }, Ghost(AccountInv { id: k.id_b }));
    (SplitBank { a: la, b: lb, ledger: Tracked(ledger) }, Tracked(f0), Tracked(f1))
}

/* SKELETON · transfer
  1. Take both locks for writing, a first.                                                 R2, R3
  2. Open the ledger with no atomic operation in the block, and do the ghost step there:
     move_money in a `proof { }` block.                                                R1, R5, W2
  3. Write the two exec balances. Both operations are safe because of what the ghost step
     said about the old balances.                                                          R4, W2
  4. Release both locks, in either order.                                                      R3
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 2: "possible arithmetic underflow/overflow" on both operations, and "precondition
  not satisfied" on whichever release you wrote first. With step 3 before step 2: the two arithmetic errors
  alone. Without one of the exec writes: "precondition not satisfied" on that account's release.
  With one lock at a time (a down in one block, a released, then b up in another block): "Cannot
  show invariant holds at end of block" on both blocks.
  Without step 4: it still verifies, but the next call would wait forever. No checkpoint can
  catch this one: look for the two releases yourself.
*/
// BEGIN SPEC
fn transfer(bk: &SplitBank, who: u64, amt: u64, Tracked(budget): Tracked<&mut GhostVar<int>>)
    requires
        bk.wf(),
        who < 2,
        old(budget).id() == bk.budget_id(who as int),
        amt <= old(budget)@,
    ensures
        final(budget).id() == old(budget).id(),
        final(budget)@ == old(budget)@ - amt,
// END SPEC
{
    let (mut va, ha) = bk.a.acquire_write();
    let (mut vb, hb) = bk.b.acquire_write();
    open_atomic_invariant!(bk.ledger.borrow() => st => {
        proof {
            move_money(
                bk.key(),
                &mut st,
                va.auth.borrow_mut(),
                vb.auth.borrow_mut(),
                budget,
                who as int,
                amt as int,
            );
        }
    });
    va.bal = va.bal - amt;
    vb.bal = vb.bal + amt;
    ha.release_write(va);
    hb.release_write(vb);
}

/* SKELETON · audit
  1. Take both locks for reading, a first, and hold them together. Borrow both Accounts.       R2
  2. Open the ledger, and in the block tie the two authorities to the content:
     balances_add_up.                                                                      R1, R2
  3. After the block, add the two exec balances. Then release both locks.                      R1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 2: "postcondition not satisfied" on `s == bk.key().total`, and "possible arithmetic
  underflow/overflow" on the sum. The same two errors come from reading a and releasing it before
  you take b, even with a block in each part, and from tying the two authorities in two separate
  blocks. With the sum before the block: the overflow error alone. With a released before the
  sum: E0505 "cannot move out of `ha` because it is borrowed" (ha is a's read handle).
  Without the releases: it still verifies, as for transfer.
*/
// BEGIN SPEC
fn audit(bk: &SplitBank) -> (s: u64)
    requires
        bk.wf(),
    ensures
        s == bk.key().total,
// END SPEC
{
    let ha = bk.a.acquire_read();
    let hb = bk.b.acquire_read();
    let va = ha.borrow();
    let vb = hb.borrow();
    open_atomic_invariant!(bk.ledger.borrow() => st => {
        proof { balances_add_up(bk.key(), &st, va.auth.borrow(), vb.auth.borrow()); }
    });
    // WHY: both locks are still held, so the ledger's equation is about these two numbers.
    let s = va.bal + vb.bal;
    ha.release_read();
    hb.release_read();
    s
}

/* SKELETON · balance_a
  1. Only a's lock is needed: take it for reading, and borrow the Account.                     R1
  2. Open the ledger. Three of its parts have their other half here: one with the lock, two
     with the caller.                                                                      R1, R4
  3. Copy the balance out, release the lock, return the number.
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without any one of the three: "postcondition not satisfied" on the ensures. With f0 and f1
  exchanged: "precondition not satisfied" on both calls (wrong ids).
*/
// BEGIN SPEC
fn balance_a(
    bk: &SplitBank,
    Tracked(f0): Tracked<&GhostVar<int>>,
    Tracked(f1): Tracked<&GhostVar<int>>,
) -> (r: u64)
    requires
        bk.wf(),
        f0.id() == bk.budget_id(0),
        f1.id() == bk.budget_id(1),
    ensures
        r == bk.key().reserve + f0@ + f1@,
// END SPEC
{
    let ha = bk.a.acquire_read();
    let va = ha.borrow();
    open_atomic_invariant!(bk.ledger.borrow() => st => {
        proof {
            va.auth.borrow().agree(&st.a);
            st.bud0.agree(f0);
            st.bud1.agree(f1);
        }
    });
    let r = va.bal;
    ha.release_read();
    r
}

// Given: the whole program. a opens with 100, of which 20 are the reserve; thread 0 may move 30 and
// thread 1 may move 50. While they run, this thread audits: the sum is 100, whatever has been moved
// so far. After the joins it holds both budgets, 10 and 0, so a has 20 + 10 + 0. None means that a
// thread failed: then its budget is lost.
// BEGIN SPEC
fn busy_day() -> (r: Option<(u64, u64)>)
    ensures
        r matches Some((s, a)) ==> s == 100 && a == 30,
{
    let (bank, Tracked(f0), Tracked(f1)) = open_bank(100, 0, Ghost(20), Ghost(30), Ghost(50));
    let bk = Arc::new(bank);
    let bk0 = bk.clone();
    let bk1 = bk.clone();
    let ghost id0 = bk.budget_id(0);
    let ghost id1 = bk.budget_id(1);
    let h0 = spawn(
        move || -> (t: Tracked<GhostVar<int>>)
            ensures
                t@.id() == id0,
                t@@ == 10,
        {
            let tracked mut mine = f0;
            transfer(&*bk0, 0, 10, Tracked(&mut mine));
            transfer(&*bk0, 0, 10, Tracked(&mut mine));
            Tracked(mine)
        },
    );
    let h1 = spawn(
        move || -> (t: Tracked<GhostVar<int>>)
            ensures
                t@.id() == id1,
                t@@ == 0,
        {
            let tracked mut mine = f1;
            transfer(&*bk1, 1, 50, Tracked(&mut mine));
            Tracked(mine)
        },
    );
    let s = audit(&*bk);
    match (h0.join(), h1.join()) {
        (Ok(t0), Ok(t1)) => {
            let Tracked(f0) = t0;
            let Tracked(f1) = t1;
            Some((s, balance_a(&*bk, Tracked(&f0), Tracked(&f1))))
        },
        _ => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each lock gives you one authority and one exec number. Only the ledger relates the two
    balances, so every function opens it while it holds the locks it needs (R1, R2). A budget is a
    reservation: nobody else can change it, and books turns it into a fact about a (R4).
H2. books: two equations (one about a and b, one about a alone), one bound, and three times `>= 0`:
    one budget's owner knows nothing about the other budget or the reserve except what books says
    (R6). move_money: three updates, the budget's in an `if` (R3, R4). open_bank: as W1, with four
    ghost variables. transfer: as W2. audit: both read locks, one block, then the sum (R2).
    balance_a: one read lock, three agrees.
H3. books:       a + b == total, total <= u64::MAX, a == reserve + bud0 + bud1, and reserve, bud0 and
                 bud1 are each >= 0
    move_money:  if who == 0 { st.bud0.update(budget, budget@ - amt); } else { … st.bud1 … }
                 xa.update(&mut st.a, xa@ - amt);   xb.update(&mut st.b, xb@ + amt);
    transfer:    in open_atomic_invariant!(bk.ledger.borrow() => st => { proof { … } }):
                 move_money(bk.key(), &mut st, va.auth.borrow_mut(), vb.auth.borrow_mut(), budget,
                     who as int, amt as int);
                 with let (mut va, ha) = bk.a.acquire_write(); and the same for b
    audit:       the same block with balances_add_up(bk.key(), &st, va.auth.borrow(), vb.auth.borrow());
*/
