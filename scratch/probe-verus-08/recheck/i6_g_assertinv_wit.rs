use vstd::prelude::*;
use vstd::atomic_ghost::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::modes::tracked_swap;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};
use vstd::resource::Loc;
use vstd::thread::{spawn, JoinHandle};
use std::sync::Arc;
verus! {
// auth = (n live, d dropped, total); tot = total carried by receipts
pub enum RcP { Ok { auth: Option<(nat, nat, nat)>, live: nat, rec: nat, tot: Option<nat> }, Bad }
pub open spec fn auth_ok(n: nat, d: nat, t: nat) -> bool { (n >= 1 && n + d == t) || (n == 0 && d + 1 == t) }
impl ResourceAlgebra for RcP {
    open spec fn valid(self) -> bool {
        match self {
            RcP::Ok { auth, live, rec, tot } => {
                &&& (auth matches Some(a) ==> auth_ok(a.0, a.1, a.2) && live <= a.0 && rec <= a.1 && (tot matches Some(t) ==> t == a.2))
                &&& (tot matches Some(t) ==> rec + 1 <= t)
            },
            RcP::Bad => false,
        }
    }
    open spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (RcP::Ok { auth: x, live: i, rec: p, tot: s }, RcP::Ok { auth: y, live: j, rec: q, tot: t }) =>
                if (x is Some && y is Some) || (s is Some && t is Some && s != t) { RcP::Bad }
                else { RcP::Ok { auth: if x is Some { x } else { y }, live: i + j, rec: p + q, tot: if s is Some { s } else { t } } },
            _ => RcP::Bad,
        }
    }
    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn commutative(a: Self, b: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}
impl PCM for RcP {
    open spec fn unit() -> Self { RcP::Ok { auth: None, live: 0, rec: 0, tot: None } }
    proof fn op_unit(self) {}
    proof fn unit_valid() {}
}
pub open spec fn au(n: nat, d: nat, t: nat) -> RcP { RcP::Ok { auth: Some((n, d, t)), live: 0, rec: 0, tot: None } }
pub open spec fn live(k: nat) -> RcP { RcP::Ok { auth: None, live: k, rec: 0, tot: None } }
pub open spec fn dropped(j: nat, t: nat) -> RcP { RcP::Ok { auth: None, live: 0, rec: j, tot: Some(t) } }
struct_with_invariants! {
struct RcBox { count: AtomicU64<_, (Resource<RcP>, Option<PointsTo<u64>>), _>, cell: PCell<u64>, loc: Ghost<Loc>, payload: Ghost<u64>, total: Ghost<nat> }
spec fn wf(&self) -> bool {
    invariant on count with (cell, loc, payload, total) is (v: u64, g: (Resource<RcP>, Option<PointsTo<u64>>)) {
        &&& g.0.loc() == loc@
        &&& exists|d: nat| g.0.value() == #[trigger] au(v as nat, d, total@)
        &&& (g.1 is Some <==> v > 0)
        &&& (g.1 matches Some(p) ==> p.id() == cell.id() && *p.value() == payload@)
    }
}
}
impl RcBox {
    fn new(x: u64, n: u64) -> (r: (RcBox, Tracked<Resource<RcP>>))
        requires 1 <= n <= 8,
        ensures r.0.wf(), r.0.payload@ == x, r.0.total@ == n, r.1@.loc() == r.0.loc@, r.1@.value() == live(n as nat),
    {
        let (cell, Tracked(perm)) = PCell::new(x);
        let tracked r = Resource::alloc(RcP::Ok { auth: Some((n as nat, 0nat, n as nat)), live: n as nat, rec: 0, tot: None });
        let tracked (a, l) = r.split(au(n as nat, 0, n as nat), live(n as nat));
        let ghost lc = l.loc();
        proof { let d = 0nat; assert(a.value() == au(n as nat, d, n as nat)); assert(<InvariantPredicate_auto_RcBox_count as AtomicInvariantPredicate<_, u64, _>>::atomic_inv((cell, Ghost(lc), Ghost(x), Ghost(n as nat)), n, (a, Some(perm)))); }
        let count = AtomicU64::new(Ghost((cell, Ghost(lc), Ghost(x), Ghost(n as nat))), n, Tracked((a, Some(perm))));
        (RcBox { count, cell, loc: Ghost(lc), payload: Ghost(x), total: Ghost(n as nat) }, Tracked(l))
    }
    fn drop_ref(&self, Tracked(h): Tracked<Resource<RcP>>) -> (r: Result<u64, Tracked<Resource<RcP>>>)
        requires self.wf(), h.loc() == self.loc@, h.value() == live(1),
        ensures r matches Ok(v) ==> v == self.payload@,
            r matches Err(t) ==> t@.loc() == self.loc@ && t@.value() == dropped(1, self.total@),
    {
        let tracked mut pm: Option<PointsTo<u64>> = None;
        let tracked mut rc: Option<Resource<RcP>> = None;
        let ghost t = self.total@;
        let prev = atomic_with_ghost!(&self.count => fetch_sub_wrapping(1); update prev -> next; ghost g => {
            let tracked (mut a, mut p) = g;
            let ghost d = choose|d: nat| a.value() == #[trigger] au(prev as nat, d, t);
            let tracked j = a.join(h);
            j.validate();
            if prev >= 2 {
                let tracked u = j.update(RcP::Ok { auth: Some(((prev - 1) as nat, d + 1, t)), live: 0, rec: 1, tot: Some(t) });
                let tracked (x, y) = u.split(au((prev - 1) as nat, d + 1, t), dropped(1, t));
                rc = Some(y);
                g = (x, p);
            } else {
                let tracked u = j.update(au(0, d, t));
                tracked_swap(&mut p, &mut pm);
                g = (u, p);
            }
        });
        if prev == 1 {
            let tracked q = pm.tracked_unwrap();
            Ok(*self.cell.borrow(Tracked(&q)))
        } else {
            Err(Tracked(rc.tracked_unwrap()))
        }
    }
}
fn driver(x: u64) -> (r: Option<u64>)
    ensures r matches Some(v) ==> v == x,
{
    let (b, Tracked(l)) = RcBox::new(x, 3);
    let b = Arc::new(b);
    let tracked (h1, r1) = l.split(live(1), live(2));
    let tracked (h2, h3) = r1.split(live(1), live(1));
    let b1 = b.clone();
    let b2 = b.clone();
    let ghost lc = b.loc@;
    let t1 = spawn(move || -> (o: Result<u64, Tracked<Resource<RcP>>>)
        ensures o matches Ok(v) ==> v == x, o matches Err(t) ==> t@.loc() == lc && t@.value() == dropped(1, 3)
        { b1.drop_ref(Tracked(h1)) });
    let t2 = spawn(move || -> (o: Result<u64, Tracked<Resource<RcP>>>)
        ensures o matches Ok(v) ==> v == x, o matches Err(t) ==> t@.loc() == lc && t@.value() == dropped(1, 3)
        { b2.drop_ref(Tracked(h2)) });
    let j1 = t1.join();
    let j2 = t2.join();
    let r3 = b.drop_ref(Tracked(h3));
    match (j1, j2) {
        (Ok(o1), Ok(o2)) => match (o1, o2, r3) {
            (Ok(v), _, _) => Some(v),
            (_, Ok(v), _) => Some(v),
            (_, _, Ok(v)) => Some(v),
            (Err(a), Err(b), Err(c)) => {
                proof {
                    let tracked j = a.get().join(b.get()).join(c.get());
                    j.validate();
                    assert(false);
                }
                Some(0)
            }
        },
        _ => None,
    }
}
}
