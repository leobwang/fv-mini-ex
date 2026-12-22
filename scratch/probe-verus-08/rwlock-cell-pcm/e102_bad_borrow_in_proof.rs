use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate, ReadHandle};
verus! {
pub struct Accounts { pub total: int }
impl RwLockPredicate<(u64, u64)> for Accounts {
    open spec fn inv(self, v: (u64, u64)) -> bool { v.0 + v.1 == self.total }
}
fn snapshot(l: &RwLock<(u64, u64), Accounts>) -> (r: (u64, u64))
    ensures r.0 + r.1 == l.pred().total,
{
    let h = l.acquire_read();
    proof { let x = *h.borrow(); }
    let v = *h.borrow();
    h.release_read();
    v
}
fn client() {
    let l = RwLock::<(u64, u64), Accounts>::new((3, 4), Ghost(Accounts { total: 7 }));
    let (v, w) = l.acquire_write();
    assert(v.0 + v.1 == 7);
    w.release_write((5, 2));
    let h1 = l.acquire_read();
    let h2 = l.acquire_read();
    let a = h1.borrow();
    let b = h2.borrow();
    proof { ReadHandle::lemma_readers_match(&h1, &h2); }
    assert(*a == *b);
    h1.release_read();
    h2.release_read();
    let s = snapshot(&l);
    assert(s.0 + s.1 == 7);
    let z = l.into_inner();
    assert(z.0 + z.1 == 7);
}
}
