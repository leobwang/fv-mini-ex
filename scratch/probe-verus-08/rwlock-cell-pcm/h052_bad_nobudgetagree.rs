use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVarAuth, GhostVar};
use vstd::thread::{spawn, JoinHandle};
use std::sync::Arc;
verus! {
type AV = (u64, Tracked<GhostVarAuth<int>>);
pub struct Acct { pub id: Loc }
impl RwLockPredicate<(u64, Tracked<GhostVarAuth<int>>)> for Acct {
    open spec fn inv(self, v: (u64, Tracked<GhostVarAuth<int>>)) -> bool { v.1@.id() == self.id && v.1@@ == v.0 }
}
pub struct K { pub ida: Loc, pub idb: Loc, pub id0: Loc, pub id1: Loc, pub reserve: int, pub total: int }
type G = (GhostVar<int>, GhostVar<int>, GhostVarAuth<int>, GhostVarAuth<int>);
pub struct Ledger;
impl InvariantPredicate<K, (GhostVar<int>, GhostVar<int>, GhostVarAuth<int>, GhostVarAuth<int>)> for Ledger {
    open spec fn inv(k: K, g: (GhostVar<int>, GhostVar<int>, GhostVarAuth<int>, GhostVarAuth<int>)) -> bool {
        &&& g.0.id() == k.ida && g.1.id() == k.idb && g.2.id() == k.id0 && g.3.id() == k.id1
        &&& g.0@ == k.reserve + g.2@ + g.3@
        &&& g.0@ + g.1@ == k.total
        &&& g.2@ >= 0 && g.3@ >= 0 && g.1@ >= 0 && k.reserve >= 0 && k.total <= u64::MAX
    }
}
struct Bank { a: RwLock<AV, Acct>, b: RwLock<AV, Acct>, inv: Tracked<AtomicInvariant<K, G, Ledger>> }
impl Bank {
    spec fn k(&self) -> K { self.inv@.constant() }
    spec fn wf(&self) -> bool { self.a.pred().id == self.k().ida && self.b.pred().id == self.k().idb && self.inv@.namespace() == 7 }
    spec fn total(&self) -> int { self.k().total }
    spec fn reserve(&self) -> int { self.k().reserve }
    spec fn budget_id(&self, k: u64) -> Loc { if k == 0 { self.k().id0 } else { self.k().id1 } }
}
fn new(a0: u64, b0: u64, Ghost(r): Ghost<int>, Ghost(bud0): Ghost<int>, Ghost(bud1): Ghost<int>) -> (o: (Bank, Tracked<GhostVar<int>>, Tracked<GhostVar<int>>))
    requires a0 == r + bud0 + bud1, a0 + b0 <= u64::MAX, r >= 0, bud0 >= 0, bud1 >= 0,
    ensures o.0.wf(), o.0.total() == a0 + b0, o.0.reserve() == r,
        o.1@.id() == o.0.budget_id(0), o.1@@ == bud0, o.2@.id() == o.0.budget_id(1), o.2@@ == bud1,
{
    let tracked (aa, af) = GhostVarAuth::<int>::new(a0 as int);
    let tracked (ba, bf) = GhostVarAuth::<int>::new(b0 as int);
    let tracked (xa, xf) = GhostVarAuth::<int>::new(bud0);
    let tracked (ya, yf) = GhostVarAuth::<int>::new(bud1);
    let ghost k = K { ida: aa.id(), idb: ba.id(), id0: xa.id(), id1: ya.id(), reserve: r, total: a0 + b0 };
    let a = RwLock::<AV, Acct>::new((a0, Tracked(aa)), Ghost(Acct { id: k.ida }));
    let b = RwLock::<AV, Acct>::new((b0, Tracked(ba)), Ghost(Acct { id: k.idb }));
    let tracked inv = AtomicInvariant::<K, G, Ledger>::new(k, (af, bf, xa, ya), 7);
    (Bank { a, b, inv: Tracked(inv) }, Tracked(xf), Tracked(yf))
}
fn transfer(bk: &Bank, k: u64, amt: u64, Tracked(budget): Tracked<&mut GhostVar<int>>)
    requires bk.wf(), k < 2, old(budget).id() == bk.budget_id(k), old(budget)@ >= amt,
    ensures final(budget).id() == old(budget).id(), final(budget)@ == old(budget)@ - amt,
{
    let ((x, Tracked(mut ax)), ha) = bk.a.acquire_write();
    let ((y, Tracked(mut ay)), hb) = bk.b.acquire_write();
    open_atomic_invariant!(bk.inv.borrow() => g => {
        proof {
            let tracked (mut fa, mut fb, mut b0, mut b1) = g;
            ax.agree(&fa);
            ay.agree(&fb);
            if k == 0 { b0.agree(budget); b0.update(budget, budget@ - amt); }
            else { b1.agree(budget); b1.update(budget, budget@ - amt); }
            ax.update(&mut fa, x - amt);
            ay.update(&mut fb, y + amt);
            g = (fa, fb, b0, b1);
        }
    });
    ha.release_write((x - amt, Tracked(ax)));
    hb.release_write((y + amt, Tracked(ay)));
}
fn audit(bk: &Bank) -> (s: u64)
    requires bk.wf(),
    ensures s == bk.total() + 1,
{
    let ra = bk.a.acquire_read();
    let rb = bk.b.acquire_read();
    let va = ra.borrow();
    let vb = rb.borrow();
    open_atomic_invariant!(bk.inv.borrow() => g => {
        proof { va.1.borrow().agree(&g.0); vb.1.borrow().agree(&g.1); }
    });
    let s = va.0 + vb.0;
    ra.release_read();
    rb.release_read();
    s
}
fn balance_a(bk: &Bank, Tracked(b0): Tracked<&GhostVar<int>>, Tracked(b1): Tracked<&GhostVar<int>>) -> (r: u64)
    requires bk.wf(), b0.id() == bk.budget_id(0), b1.id() == bk.budget_id(1),
    ensures r == bk.reserve() + b0@ + b1@,
{
    let ra = bk.a.acquire_read();
    let va = ra.borrow();
    open_atomic_invariant!(bk.inv.borrow() => g => {
        proof { va.1.borrow().agree(&g.0); g.2.agree(b0); g.3.agree(b1); }
    });
    let r = va.0;
    ra.release_read();
    r
}
fn driver() -> (r: Option<(u64, u64)>)
    ensures r matches Some((s, a)) ==> s == 100 && a == 30,
{
    let (bk, Tracked(f0), Tracked(f1)) = new(100, 0, Ghost(20), Ghost(30), Ghost(50));
    let bk = Arc::new(bk);
    let b0 = bk.clone();
    let b1 = bk.clone();
    let ghost id0 = bk.budget_id(0);
    let ghost id1 = bk.budget_id(1);
    let h0 = spawn(move || -> (o: Tracked<GhostVar<int>>) ensures o@.id() == id0, o@@ == 10 {
        let tracked mut f = f0;
        transfer(&*b0, 0, 10, Tracked(&mut f));
        transfer(&*b0, 0, 10, Tracked(&mut f));
        Tracked(f)
    });
    let h1 = spawn(move || -> (o: Tracked<GhostVar<int>>) ensures o@.id() == id1, o@@ == 0 {
        let tracked mut f = f1;
        transfer(&*b1, 1, 50, Tracked(&mut f));
        Tracked(f)
    });
    let s = audit(&*bk);
    match (h0.join(), h1.join()) {
        (Ok(t0), Ok(t1)) => {
            let Tracked(g0) = t0;
            let Tracked(g1) = t1;
            let a = balance_a(&*bk, Tracked(&g0), Tracked(&g1));
            Some((s, a))
        }
        _ => None,
    }
}
}
